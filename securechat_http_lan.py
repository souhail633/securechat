#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""SecureChat HTTP LAN PC <-> Android (Chrome): RSA-3072-OAEP + AES-128/256-GCM.

- Le PC sert une page HTML autonome sur son interface reseau local (Wi-Fi/Ethernet), sans TLS.
- Le navigateur genere une cle AES aleatoire (128 ou 256 bits) et la protege avec RSA-OAEP/SHA-256.
- Le PC dechiffre cette cle avec sa cle privee RSA (jamais envoyee au telephone).
- Les messages sont chiffres/authentifies sur les appareils avec AES-128-GCM ou AES-256-GCM.
- Authentification du telephone: un code a 6 chiffres affiche sur le PC doit etre saisi
  sur le telephone; il voyage dans le message RSA-OAEP (jamais en clair). 3 essais
  maximum, puis verrouillage jusqu'a la commande /code sur le PC.
- L'empreinte affichee par la page est recalculee a partir de la cle RSA recue.
- Fenetre d'horodatage: +/- 24 heures; anti-rejeu conserve.

Aucune dependance externe: AES-GCM, RSA-OAEP et SHA-256/MGF1 sont ecrits a la main
(seule la bibliotheque standard Python est utilisee).

Lancement:
    python gcm_phone_rsa.py serveur --port 5000 --nom PC
    python gcm_phone_rsa.py test        (test complet: echange reel + attaques)

Ouvrir sur Android (meme Wi-Fi):
    http://IP_DU_PC:5000
    puis comparer l'empreinte et saisir le code a 6 chiffres affiche dans le terminal.

Note de securite: ce prototype utilise HTTP local. RSA-OAEP protege la cle AES contre
l'observation passive, mais HTTP ne permet pas d'authentifier le serveur contre un
attaquant actif (MITM). Pour un usage reel, deployer HTTPS avec certificat valide/
pinne et faire auditer le protocole. Le JavaScript AES-GCM/RSA-OAEP embarque est
fourni pour demonstration pedagogique; preferer une implementation crypto auditee.
"""

import argparse
import base64
import hashlib
import hmac
import json
import os
import secrets
import socket
import struct
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

# =====================================================================
# Cryptographie ecrite a la main (aucune bibliotheque externe)
#   AES-128/256 + GCM, RSA-3072 (Miller-Rabin), OAEP SHA-256 / MGF1-SHA-256, DER SPKI.
#   Seuls hashlib, hmac, secrets et struct (bibliotheque standard) sont utilises.
#   Version pedagogique: pas de protection contre les attaques par temps d'execution.
# =====================================================================
# ----------------------------------------------------------------------------
# AES
# ----------------------------------------------------------------------------
def _build_sbox():
    # S-box AES : inverse multiplicatif dans GF(2^8) puis transformation affine
    sbox = [0] * 256
    p = q = 1
    while True:
        # p *= 3
        p = p ^ ((p << 1) & 0xFF) ^ (0x1B if p & 0x80 else 0)
        # q /= 3
        q ^= q << 1
        q ^= q << 2
        q ^= q << 4
        q &= 0xFF
        if q & 0x80:
            q ^= 0x09
        x = q ^ ((q << 1) | (q >> 7)) & 0xFF ^ ((q << 2) | (q >> 6)) & 0xFF \
            ^ ((q << 3) | (q >> 5)) & 0xFF ^ ((q << 4) | (q >> 4)) & 0xFF
        sbox[p] = (x ^ 0x63) & 0xFF
        if p == 1:
            break
    sbox[0] = 0x63
    return sbox


_SBOX = _build_sbox()


def _xtime(a):
    a <<= 1
    return (a ^ 0x11B) & 0xFF if a & 0x100 else a


class AES:
    """Chiffrement d'un bloc de 16 octets (clé de 16 ou 32 octets)."""

    def __init__(self, key: bytes):
        if len(key) not in (16, 32):
            raise ValueError("clé AES : 16 ou 32 octets")
        self.nr = {16: 10, 32: 14}[len(key)]
        self.round_keys = self._expand(key)

    def _expand(self, key):
        nk = len(key) // 4
        w = [list(key[4 * i:4 * i + 4]) for i in range(nk)]
        rcon = 1
        for i in range(nk, 4 * (self.nr + 1)):
            t = list(w[i - 1])
            if i % nk == 0:
                t = t[1:] + t[:1]
                t = [_SBOX[b] for b in t]
                t[0] ^= rcon
                rcon = _xtime(rcon)
            elif nk > 6 and i % nk == 4:
                t = [_SBOX[b] for b in t]
            w.append([a ^ b for a, b in zip(w[i - nk], t)])
        return [sum(w[4 * r:4 * r + 4], []) for r in range(self.nr + 1)]

    def encrypt_block(self, block: bytes) -> bytes:
        s = [b ^ k for b, k in zip(block, self.round_keys[0])]
        for r in range(1, self.nr + 1):
            s = [_SBOX[b] for b in s]                                   # SubBytes
            s = [s[(i + 4 * (i % 4)) % 16] for i in range(16)]          # ShiftRows
            if r != self.nr:                                            # MixColumns
                m = []
                for c in range(0, 16, 4):
                    a0, a1, a2, a3 = s[c:c + 4]
                    t = a0 ^ a1 ^ a2 ^ a3
                    m += [a0 ^ t ^ _xtime(a0 ^ a1), a1 ^ t ^ _xtime(a1 ^ a2),
                          a2 ^ t ^ _xtime(a2 ^ a3), a3 ^ t ^ _xtime(a3 ^ a0)]
                s = m
            s = [b ^ k for b, k in zip(s, self.round_keys[r])]          # AddRoundKey
        return bytes(s)


# ----------------------------------------------------------------------------
# GCM
# ----------------------------------------------------------------------------
_R = 0xE1 << 120


def _gf_mult(x: int, y: int) -> int:
    z, v = 0, y
    for i in range(127, -1, -1):
        if (x >> i) & 1:
            z ^= v
        v = (v >> 1) ^ _R if v & 1 else v >> 1
    return z


def _ghash(h: int, aad: bytes, ct: bytes) -> int:
    def blocks(data):
        for i in range(0, len(data), 16):
            yield int.from_bytes(data[i:i + 16].ljust(16, b"\0"), "big")
    y = 0
    for b in blocks(aad):
        y = _gf_mult(y ^ b, h)
    for b in blocks(ct):
        y = _gf_mult(y ^ b, h)
    lens = (len(aad) * 8 << 64) | (len(ct) * 8)
    return _gf_mult(y ^ lens, h)


def _ctr(aes: AES, j0: bytes, data: bytes) -> bytes:
    out = bytearray()
    prefix, ctr = j0[:12], struct.unpack(">I", j0[12:])[0]
    for i in range(0, len(data), 16):
        ctr = (ctr + 1) & 0xFFFFFFFF
        ks = aes.encrypt_block(prefix + struct.pack(">I", ctr))
        out += bytes(a ^ b for a, b in zip(data[i:i + 16], ks))
    return bytes(out)


def _gcm_core(key, nonce, aad):
    if len(nonce) != 12:
        raise ValueError("nonce GCM : 12 octets")
    aes = AES(key)
    h = int.from_bytes(aes.encrypt_block(b"\0" * 16), "big")
    j0 = nonce + b"\0\0\0\1"
    return aes, h, j0


class InvalidTag(Exception):
    """Étiquette GCM invalide : message altéré ou mauvaise clé."""


def aesgcm_encrypt(key: bytes, nonce: bytes, plaintext: bytes, aad: bytes = b"") -> bytes:
    """Retourne chiffré || étiquette (16 octets), comme AESGCM.encrypt()."""
    aes, h, j0 = _gcm_core(key, nonce, aad)
    ct = _ctr(aes, j0, plaintext)
    s = _ghash(h, aad, ct)
    tag = (s ^ int.from_bytes(aes.encrypt_block(j0), "big")).to_bytes(16, "big")
    return ct + tag


def aesgcm_decrypt(key: bytes, nonce: bytes, data: bytes, aad: bytes = b"") -> bytes:
    """Vérifie l'étiquette puis déchiffre. Lève ValueError si le message est altéré."""
    if len(data) < 16:
        raise ValueError("données trop courtes")
    aes, h, j0 = _gcm_core(key, nonce, aad)
    ct, tag = data[:-16], data[-16:]
    s = _ghash(h, aad, ct)
    expected = (s ^ int.from_bytes(aes.encrypt_block(j0), "big")).to_bytes(16, "big")
    if not hmac.compare_digest(expected, tag):
        raise InvalidTag("étiquette GCM invalide")
    return _ctr(aes, j0, ct)


class AESGCM:
    """Interface AESGCM classique : encrypt / decrypt avec nonce de 12 octets."""

    def __init__(self, key: bytes):
        if len(key) not in (16, 32):
            raise ValueError("clé AES : 16 ou 32 octets")
        self.key = bytes(key)

    def encrypt(self, nonce: bytes, data: bytes, aad: bytes = None) -> bytes:
        return aesgcm_encrypt(self.key, nonce, data, aad or b"")

    def decrypt(self, nonce: bytes, data: bytes, aad: bytes = None) -> bytes:
        return aesgcm_decrypt(self.key, nonce, data, aad or b"")


# ----------------------------------------------------------------------------
# RSA
# ----------------------------------------------------------------------------
_SMALL_PRIMES = [p for p in range(3, 2000, 2) if all(p % d for d in range(3, int(p ** .5) + 1, 2))]


def _is_probable_prime(n: int, rounds: int = 40) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for p in _SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for _ in range(rounds):
        a = secrets.randbelow(n - 3) + 2
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def _gen_prime(bits: int, e: int) -> int:
    while True:
        c = secrets.randbits(bits) | (1 << (bits - 1)) | (1 << (bits - 2)) | 1
        if (c - 1) % e != 0 and _is_probable_prime(c):
            return c


class RSAPublicKey:
    def __init__(self, n: int, e: int):
        self.n, self.e = n, e
        self.k = (n.bit_length() + 7) // 8

    def public_der(self) -> bytes:
        """DER SubjectPublicKeyInfo (même format que l'export 'spki' de WebCrypto)."""
        def tlv(tag, body):
            n = len(body)
            if n < 128:
                l = bytes([n])
            else:
                lb = n.to_bytes((n.bit_length() + 7) // 8, "big")
                l = bytes([0x80 | len(lb)]) + lb
            return bytes([tag]) + l + body

        def integer(v):
            b = v.to_bytes((v.bit_length() + 8) // 8, "big")
            return tlv(0x02, b)
        rsa_oid = bytes.fromhex("06092a864886f70d010101") + b"\x05\x00"
        pub = tlv(0x30, integer(self.n) + integer(self.e))
        return tlv(0x30, tlv(0x30, rsa_oid) + tlv(0x03, b"\0" + pub))

    def fingerprint(self) -> str:
        """Empreinte SHA-256 du DER, groupée par 4 hexa comme dans le terminal."""
        h = hashlib.sha256(self.public_der()).hexdigest()
        return " ".join(h[i:i + 4] for i in range(0, 64, 4))

    def encrypt_oaep(self, message: bytes, label: bytes = b"") -> bytes:
        return _oaep_encrypt(self, message, label)


class RSAPrivateKey:
    def __init__(self, n, e, d, p, q):
        self.n, self.e, self.d, self.p, self.q = n, e, d, p, q
        self.dp, self.dq, self.qinv = d % (p - 1), d % (q - 1), pow(q, -1, p)
        self.k = (n.bit_length() + 7) // 8

    @property
    def key_size(self) -> int:
        return self.n.bit_length()

    @property
    def public_key(self) -> RSAPublicKey:
        return RSAPublicKey(self.n, self.e)

    def _raw_decrypt(self, c: int) -> int:           # déchiffrement par restes chinois
        m1, m2 = pow(c, self.dp, self.p), pow(c, self.dq, self.q)
        h = (self.qinv * (m1 - m2)) % self.p
        return m2 + h * self.q

    def decrypt_oaep(self, ciphertext: bytes, label: bytes = b"") -> bytes:
        return _oaep_decrypt(self, ciphertext, label)


def generate_rsa(bits: int = 3072, e: int = 65537) -> RSAPrivateKey:
    while True:
        p, q = _gen_prime(bits // 2, e), _gen_prime(bits // 2, e)
        if p != q and (p * q).bit_length() == bits:
            break
    if p < q:
        p, q = q, p
    d = pow(e, -1, (p - 1) * (q - 1) // _gcd(p - 1, q - 1))
    return RSAPrivateKey(p * q, e, d, p, q)


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ----------------------------------------------------------------------------
# OAEP (SHA-256, MGF1-SHA-256), RFC 8017
# ----------------------------------------------------------------------------
_HLEN = 32


def _mgf1(seed: bytes, length: int) -> bytes:
    out = b""
    for counter in range((length + _HLEN - 1) // _HLEN):
        out += hashlib.sha256(seed + struct.pack(">I", counter)).digest()
    return out[:length]


def _xor(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))


def _oaep_encrypt(pub: RSAPublicKey, m: bytes, label: bytes) -> bytes:
    k = pub.k
    if len(m) > k - 2 * _HLEN - 2:
        raise ValueError("message trop long pour OAEP")
    lhash = hashlib.sha256(label).digest()
    db = lhash + b"\0" * (k - len(m) - 2 * _HLEN - 2) + b"\x01" + m
    seed = secrets.token_bytes(_HLEN)
    masked_db = _xor(db, _mgf1(seed, k - _HLEN - 1))
    masked_seed = _xor(seed, _mgf1(masked_db, _HLEN))
    em = b"\0" + masked_seed + masked_db
    return pow(int.from_bytes(em, "big"), pub.e, pub.n).to_bytes(k, "big")


def _oaep_decrypt(priv: RSAPrivateKey, c: bytes, label: bytes) -> bytes:
    k = priv.k
    err = ValueError("déchiffrement OAEP impossible")
    if len(c) != k or k < 2 * _HLEN + 2:
        raise err
    ci = int.from_bytes(c, "big")
    if ci >= priv.n:
        raise err
    em = priv._raw_decrypt(ci).to_bytes(k, "big")
    y, masked_seed, masked_db = em[0], em[1:1 + _HLEN], em[1 + _HLEN:]
    seed = _xor(masked_seed, _mgf1(masked_db, _HLEN))
    db = _xor(masked_db, _mgf1(seed, k - _HLEN - 1))
    lhash, rest = db[:_HLEN], db[_HLEN:]
    sep = rest.find(b"\x01")
    ok = (y == 0) & hmac.compare_digest(lhash, hashlib.sha256(label).digest())
    ok &= sep >= 0 and rest[:sep].strip(b"\0") == b""
    if not ok:                      # message d'erreur unique (pas d'oracle)
        raise err
    return rest[sep + 1:]


AAD = b"gcm-phone-chat v2"
MAX_AGE_MS = 24 * 60 * 60 * 1000  # 24 heures (tolerance d'horloge; le rejeu est bloque par le registre des nonces)
CODE_LEN = 6
MAX_CODE_TRIES = 3
MAX_FRAME = 60_000
RSA_BITS = 3072
AES_KEY_SIZES = (16, 32)  # 16 octets = AES-128-GCM, 32 octets = AES-256-GCM


# ---------------------------------------------------------------------
# Client web: SHA-256 + MGF1 + RSA-OAEP (public-key operation) et AES-GCM
# ---------------------------------------------------------------------
PAGE = r'''<!doctype html>
<html lang="fr">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="color-scheme" content="light dark">
<title>SecureChat RSA + AES-GCM</title>
<style>
:root{--bg:#f3f6f6;--card:#fff;--text:#1a1f2b;--muted:#5c6b73;--line:#d6dfdf;--accent:#0f6e56;--me:#d8efe8;--peer:#fff;--err:#c0392b;--warn:#8a5a00}
@media(prefers-color-scheme:dark){:root{--bg:#10181a;--card:#182326;--text:#e8eeee;--muted:#9fb0b4;--line:#2a3a3e;--accent:#2f8f83;--me:#1d4a42;--peer:#1f2e32;--err:#ff8a78;--warn:#e0a030}}
*{box-sizing:border-box}html,body{height:100%;margin:0}body{font-family:system-ui,-apple-system,"Segoe UI",sans-serif;background:var(--bg);color:var(--text);padding-top:env(safe-area-inset-top);padding-bottom:env(safe-area-inset-bottom)}
.view{display:none;height:100%}.view.on{display:flex;flex-direction:column}#setup{padding:24px 20px;max-width:540px;margin:0 auto;overflow-y:auto;width:100%}
h1{font-size:24px;margin:8px 0 2px;color:var(--accent)}.sub{color:var(--muted);margin:0 0 20px}label{display:block;font-weight:600;margin:16px 0 6px}input,select{width:100%;font-size:16px;padding:12px;border:1px solid var(--line);border-radius:10px;background:var(--card);color:var(--text)}
button{font-size:16px;border:0;border-radius:10px;padding:12px 18px;background:var(--accent);color:white;font-weight:650}button:disabled{opacity:.55}#go{width:100%;margin-top:20px;padding:14px}#err{color:var(--err);min-height:24px;margin-top:12px;font-size:14px}.hint,.note{color:var(--muted);font-size:13px;line-height:1.5}.note{margin-top:22px;padding:12px 14px;border-left:4px solid var(--accent);background:var(--card);border-radius:6px}
.fingerprint{font-family:ui-monospace,monospace;font-size:12px;overflow-wrap:anywhere;color:var(--accent);font-weight:700}header{display:flex;align-items:center;gap:10px;padding:10px 14px;background:var(--card);border-bottom:1px solid var(--line)}#info{flex:1;font-size:13px;font-weight:650}#dot{width:10px;height:10px;border-radius:50%;background:var(--err);flex:none}#dot.ok{background:#2ca25f}#quit{padding:6px 12px;font-size:14px;background:transparent;color:var(--muted);border:1px solid var(--line)}
#list{flex:1;overflow-y:auto;padding:14px;display:flex;flex-direction:column;gap:8px}.m{max-width:84%;padding:8px 12px;border-radius:14px;background:var(--peer);border:1px solid var(--line);overflow-wrap:anywhere;white-space:pre-wrap;align-self:flex-start}.m.me{align-self:flex-end;background:var(--me);border-color:transparent}.m .who{display:block;font-size:12px;font-weight:700;color:var(--accent);margin-bottom:2px}.m .time{display:block;font-size:11px;color:var(--muted);text-align:right;margin-top:3px}.sys{align-self:center;color:var(--warn);font-size:13px;text-align:center;max-width:94%}#bar{display:flex;gap:8px;padding:10px 12px;background:var(--card);border-top:1px solid var(--line)}#msg{flex:1;min-width:0}
</style>
</head>
<body>
<section id="setup" class="view on">
  <h1>SecureChat</h1><p class="sub">Échange RSA-OAEP · Messages AES-128 / AES-256-GCM</p>
  <label for="name">Votre nom</label><input id="name" value="Téléphone" maxlength="30" autocomplete="off">
  <label for="aesBits">Algorithme symétrique (AES-GCM)</label>
  <select id="aesBits">
    <option value="256" selected>AES-256-GCM (clé 256 bits / 32 octets)</option>
    <option value="128">AES-128-GCM (clé 128 bits / 16 octets)</option>
  </select>
  <p class="hint">Une clé AES aléatoire (128 ou 256 bits) sera créée sur le téléphone puis envoyée au PC sous forme chiffrée par RSA-OAEP avec SHA-256.</p>
  <label>Empreinte de la clé publique RSA du serveur</label><div id="fp" class="fingerprint">Chargement…</div>
  <p class="hint">Cette empreinte est recalculée ici à partir de la clé reçue. Comparez-la avec celle affichée dans le terminal du PC : si elle diffère, n'allez pas plus loin.</p>
  <label for="code">Code d'appairage (affiché sur le PC)</label><input id="code" inputmode="numeric" pattern="[0-9]*" maxlength="6" placeholder="6 chiffres" autocomplete="off">
  <p class="hint">Le code prouve au PC que cet appareil est bien le vôtre. Il est envoyé chiffré avec la clé AES, jamais en clair. 3 essais maximum.</p>
  <div id="err"></div><button id="go">Établir la session sécurisée</button>
  <div class="note">Les messages sont chiffrés dans le navigateur avant leur envoi. Le serveur relaie les trames chiffrées. Tolérance d'horodatage : 24 heures. Cette démonstration utilise HTTP sur le réseau local : elle ne protège pas contre un attaquant actif capable de remplacer la page ou la clé publique.</div>
</section>
<section id="chat" class="view">
  <header><span id="dot"></span><span id="info">Session</span><button id="quit">Quitter</button></header>
  <div id="list"></div>
  <div id="bar"><input id="msg" placeholder="Votre message" autocomplete="off" enterkeyhint="send"><button id="send">Envoyer</button></div>
</section>

<script>
'use strict';

// ---------- SHA-256 pur JavaScript (utilise uniquement pour OAEP/MGF1) ----------
const SHA_K = new Uint32Array([
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
]);
function rotr(x,n){return (x>>>n)|(x<<(32-n));}
function sha256(msg){
  const bitLen=msg.length*8, total=Math.ceil((msg.length+9)/64)*64;
  const data=new Uint8Array(total);data.set(msg);data[msg.length]=0x80;
  const dv=new DataView(data.buffer);dv.setUint32(total-8,Math.floor(bitLen/0x100000000));dv.setUint32(total-4,bitLen>>>0);
  const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]);
  const w=new Uint32Array(64);
  for(let off=0;off<total;off+=64){
    for(let i=0;i<16;i++)w[i]=dv.getUint32(off+4*i);
    for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2],s0=rotr(a,7)^rotr(a,18)^(a>>>3),s1=rotr(b,17)^rotr(b,19)^(b>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}
    let [a,b,c,d,e,f,g,hh]=h;
    for(let i=0;i<64;i++){const S1=rotr(e,6)^rotr(e,11)^rotr(e,25),ch=(e&f)^(~e&g),t1=(hh+S1+ch+SHA_K[i]+w[i])>>>0;const S0=rotr(a,2)^rotr(a,13)^rotr(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;hh=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
    h[0]=(h[0]+a)>>>0;h[1]=(h[1]+b)>>>0;h[2]=(h[2]+c)>>>0;h[3]=(h[3]+d)>>>0;h[4]=(h[4]+e)>>>0;h[5]=(h[5]+f)>>>0;h[6]=(h[6]+g)>>>0;h[7]=(h[7]+hh)>>>0;
  }
  const out=new Uint8Array(32),ov=new DataView(out.buffer);for(let i=0;i<8;i++)ov.setUint32(i*4,h[i]);return out;
}
function concatBytes(...parts){const out=new Uint8Array(parts.reduce((n,p)=>n+p.length,0));let o=0;for(const p of parts){out.set(p,o);o+=p.length;}return out;}
function xorBytes(a,b){const o=new Uint8Array(a.length);for(let i=0;i<a.length;i++)o[i]=a[i]^b[i];return o;}
function mgf1(seed,len){const out=new Uint8Array(len);let off=0;for(let c=0;off<len;c++){const ctr=new Uint8Array(4);new DataView(ctr.buffer).setUint32(0,c);const h=sha256(concatBytes(seed,ctr));const n=Math.min(h.length,len-off);out.set(h.slice(0,n),off);off+=n;}return out;}
function bytesToBigInt(bytes){let x=0n;for(const b of bytes)x=(x<<8n)|BigInt(b);return x;}
function bigIntToBytes(x,len){const out=new Uint8Array(len);for(let i=len-1;i>=0;i--){out[i]=Number(x&255n);x>>=8n;}if(x!==0n)throw new Error('Entier RSA trop grand');return out;}
function modPow(base,exp,mod){let r=1n;base%=mod;while(exp>0n){if(exp&1n)r=(r*base)%mod;base=(base*base)%mod;exp>>=1n;}return r;}
function hexToBigInt(h){return BigInt('0x'+h);}
function rsaOaepEncrypt(publicNHex,publicEHex,message){
  const n=hexToBigInt(publicNHex),e=hexToBigInt(publicEHex),k=Math.ceil(n.toString(2).length/8),hLen=32;
  if(message.length>k-2*hLen-2)throw new Error('Message trop long pour RSA-OAEP');
  const lHash=sha256(new Uint8Array(0)),psLen=k-message.length-2*hLen-2;
  const db=concatBytes(lHash,new Uint8Array(psLen),new Uint8Array([1]),message);
  const seed=new Uint8Array(hLen);crypto.getRandomValues(seed);
  const maskedDB=xorBytes(db,mgf1(seed,k-hLen-1));
  const maskedSeed=xorBytes(seed,mgf1(maskedDB,hLen));
  const em=concatBytes(new Uint8Array([0]),maskedSeed,maskedDB);
  const m=bytesToBigInt(em);if(m>=n)throw new Error('Encodage OAEP invalide');
  return bigIntToBytes(modPow(m,e,n),k);
}

// ---------- Empreinte: SHA-256 du DER SubjectPublicKeyInfo, recalculee depuis (n,e) ----------
function derLen(n){return n<128?new Uint8Array([n]):n<256?new Uint8Array([0x81,n]):new Uint8Array([0x82,n>>8,n&255]);}
function der(tag,body){return concatBytes(new Uint8Array([tag]),derLen(body.length),body);}
function derInt(hex){if(hex.length%2)hex='0'+hex;let b=Uint8Array.from(hex.match(/.{2}/g),x=>parseInt(x,16));let i=0;while(i<b.length-1&&b[i]===0)i++;b=b.slice(i);if(b[0]&0x80)b=concatBytes(new Uint8Array([0]),b);return der(0x02,b);}
function spkiFingerprint(nHex,eHex){
  const rsaPub=der(0x30,concatBytes(derInt(nHex),derInt(eHex)));
  const algId=new Uint8Array([0x30,0x0d,0x06,0x09,0x2a,0x86,0x48,0x86,0xf7,0x0d,0x01,0x01,0x01,0x05,0x00]);
  const spki=der(0x30,concatBytes(algId,der(0x03,concatBytes(new Uint8Array([0]),rsaPub))));
  return Array.from(sha256(spki),x=>x.toString(16).padStart(2,'0')).join('');
}

// ---------- AES-128 / AES-256-GCM JavaScript autonome (pour HTTP sur le LAN) ----------
const GCM=(function(){
  function gm(a,b){let p=0;while(b){if(b&1)p^=a;a<<=1;if(a&256)a^=0x11b;b>>=1;}return p;}
  function rot8(x,k){return ((x<<k)|(x>>(8-k)))&255;}
  const SBOX=(()=>{const inv=new Uint8Array(256);for(let x=1;x<256;x++)for(let y=1;y<256;y++)if(gm(x,y)===1){inv[x]=y;break;}const s=new Uint8Array(256);for(let x=0;x<256;x++){let b=inv[x],v=b;for(let k=1;k<=4;k++)v^=rot8(b,k);s[x]=v^0x63;}return s;})();
  const M2=new Uint8Array(256),M3=new Uint8Array(256);for(let i=0;i<256;i++){M2[i]=gm(i,2);M3[i]=gm(i,3);}
  const RCON=[0,1,2,4,8,16,32,64,128,27,54];
  function expand(key){const nk=key.length/4,nr=nk+6,total=4*(nr+1),w=new Uint8Array(total*4);w.set(key);for(let i=nk;i<total;i++){let t=[w[4*i-4],w[4*i-3],w[4*i-2],w[4*i-1]];if(i%nk===0){t=[SBOX[t[1]],SBOX[t[2]],SBOX[t[3]],SBOX[t[0]]];t[0]^=RCON[i/nk];}else if(nk>6&&i%nk===4)t=t.map(x=>SBOX[x]);for(let j=0;j<4;j++)w[4*i+j]=w[4*(i-nk)+j]^t[j];}return {w,nr};}
  function encBlock(ks,input){const s=Uint8Array.from(input),t=new Uint8Array(16);const add=r=>{for(let i=0;i<16;i++)s[i]^=ks.w[16*r+i];};const subShift=()=>{for(let c=0;c<4;c++)for(let r=0;r<4;r++)t[r+4*c]=SBOX[s[r+4*((c+r)%4)]];s.set(t);};const mix=()=>{for(let c=0;c<4;c++){const o=4*c,a=s[o],b=s[o+1],d=s[o+2],e=s[o+3];s[o]=M2[a]^M3[b]^d^e;s[o+1]=a^M2[b]^M3[d]^e;s[o+2]=a^b^M2[d]^M3[e];s[o+3]=M3[a]^b^d^M2[e];}};add(0);for(let r=1;r<ks.nr;r++){subShift();mix();add(r);}subShift();add(ks.nr);return s;}
  function bytesBig(b){let x=0n;for(const v of b)x=(x<<8n)|BigInt(v);return x;}
  function bigBytes(x){const b=new Uint8Array(16);for(let i=15;i>=0;i--){b[i]=Number(x&255n);x>>=8n;}return b;}
  function mul128(x,y){let z=0n,v=y;for(let i=127n;i>=0n;i--){if((x>>i)&1n)z^=v;const l=v&1n;v>>=1n;if(l)v^=0xe1000000000000000000000000000000n;}return z;}
  function pad16(b){const n=(16-b.length%16)%16;return n?concatBytes(b,new Uint8Array(n)):b;}
  function u64(n){const b=new Uint8Array(8),v=new DataView(b.buffer);const hi=Math.floor(n/0x100000000),lo=n>>>0;v.setUint32(0,hi);v.setUint32(4,lo);return b;}
  function ghash(h,aad,ct){const data=concatBytes(pad16(aad),pad16(ct),u64(aad.length*8),u64(ct.length*8));let y=0n;for(let o=0;o<data.length;o+=16)y=mul128(y^bytesBig(data.slice(o,o+16)),h);return y;}
  function inc32(b){const o=Uint8Array.from(b);for(let i=15;i>=12;i--){o[i]=(o[i]+1)&255;if(o[i]!==0)break;}return o;}
  function ctr(ks,j0,data){const out=new Uint8Array(data.length);let counter=Uint8Array.from(j0);for(let off=0;off<data.length;off+=16){counter=inc32(counter);const stream=encBlock(ks,counter),n=Math.min(16,data.length-off);for(let i=0;i<n;i++)out[off+i]=data[off+i]^stream[i];}return out;}
  function encrypt(key,nonce,plain,aad){if((key.length!==16&&key.length!==32)||nonce.length!==12)throw new Error('AES-GCM attend une cle de 16 ou 32 octets et un nonce de 12 octets');const ks=expand(key),h=bytesBig(encBlock(ks,new Uint8Array(16))),j0=concatBytes(nonce,new Uint8Array([0,0,0,1])),ct=ctr(ks,j0,plain),tag=xorBytes(encBlock(ks,j0),bigBytes(ghash(h,aad,ct)));return concatBytes(ct,tag);}
  function decrypt(key,nonce,data,aad){if((key.length!==16&&key.length!==32)||nonce.length!==12)throw new Error('AES-GCM attend une cle de 16 ou 32 octets et un nonce de 12 octets');if(data.length<16)throw new Error('Trame GCM trop courte');const ks=expand(key),h=bytesBig(encBlock(ks,new Uint8Array(16))),j0=concatBytes(nonce,new Uint8Array([0,0,0,1])),ct=data.slice(0,-16),tag=data.slice(-16),expected=xorBytes(encBlock(ks,j0),bigBytes(ghash(h,aad,ct)));let diff=0;for(let i=0;i<16;i++)diff|=tag[i]^expected[i];if(diff!==0)throw new Error('Authentification GCM echouee');return ctr(ks,j0,ct);}
  return {encrypt,decrypt};
})();

const AAD=new TextEncoder().encode('gcm-phone-chat v2');
const MAX_AGE_MS=24*60*60*1000;
const utf8=s=>new TextEncoder().encode(s);
const unutf8=b=>new TextDecoder('utf-8',{fatal:true}).decode(b);
const toB64=b=>{let s='';for(const x of b)s+=String.fromCharCode(x);return btoa(s);};
const fromB64=s=>{const x=atob(s),b=new Uint8Array(x.length);for(let i=0;i<x.length;i++)b[i]=x.charCodeAt(i);return b;};
function randomBytes(n){const b=new Uint8Array(n);crypto.getRandomValues(b);return b;}
function makeChat(key,name){const sid=randomBytes(8);let seq=0;const seen=new Set();return {
  seal(text){if(seq>=0xffffffff)throw new Error('Limite de messages atteinte; reconnectez-vous');const nonce=new Uint8Array(12);nonce.set(sid);new DataView(nonce.buffer).setUint32(8,seq++);const pt=utf8(JSON.stringify({ts:Date.now(),n:name,t:text}));return concatBytes(nonce,GCM.encrypt(key,nonce,pt,AAD));},
  open(frame){if(frame.length<29)throw new Error('Trame trop courte');const nonce=frame.slice(0,12),from=Array.from(nonce.slice(0,8),x=>x.toString(16).padStart(2,'0')).join('');const mine=Array.from(sid,x=>x.toString(16).padStart(2,'0')).join('');if(from===mine)return null;const seqNo=new DataView(nonce.buffer,nonce.byteOffset,12).getUint32(8);const msg=JSON.parse(unutf8(GCM.decrypt(key,nonce,frame.slice(12),AAD)));if(typeof msg.t!=='string'||typeof msg.ts!=='number')throw new Error('Contenu invalide');if(Math.abs(Date.now()-msg.ts)>MAX_AGE_MS)throw new Error('Message hors de la fenetre de 24 h (horloge/rejeu)');const id=from+':'+seqNo;if(seen.has(id))throw new Error('Message rejoue');seen.add(id);return {n:String(msg.n||'?'),t:msg.t,ts:msg.ts};}
};}

(function(){
  const $=id=>document.getElementById(id);let chat=null,key=null,after=0,gen=null,running=false,pubInfo=null;
  function addSys(s){const d=document.createElement('div');d.className='sys';d.textContent=s;$('list').appendChild(d);$('list').scrollTop=$('list').scrollHeight;}
  function addMsg(me,who,text,ts){const d=document.createElement('div');d.className='m'+(me?' me':'');if(!me){const w=document.createElement('span');w.className='who';w.textContent=who;d.appendChild(w);}d.appendChild(document.createTextNode(text));const t=document.createElement('span');t.className='time';t.textContent=new Date(ts).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'});d.appendChild(t);$('list').appendChild(d);$('list').scrollTop=$('list').scrollHeight;}
  function status(ok){$('dot').className=ok?'ok':'';}
  async function loadFingerprint(){pubInfo=null;try{
    const r=await fetch('/public-key',{cache:'no-store'});if(!r.ok)throw new Error('HTTP '+r.status);const j=await r.json();
    if(typeof j.n!=='string'||typeof j.e!=='string'||!/^[0-9a-f]+$/i.test(j.n)||!/^[0-9a-f]+$/i.test(j.e))throw new Error('Clé publique mal formée');
    if(hexToBigInt(j.n).toString(2).length<2048)throw new Error('Clé RSA trop courte (moins de 2048 bits)');
    const fp=spkiFingerprint(j.n,j.e);$('fp').textContent=fp.match(/.{1,4}/g).join(' ');
    if(typeof j.fingerprint==='string'&&j.fingerprint.toLowerCase()!==fp)throw new Error("L'empreinte annoncée par le serveur ne correspond pas à la clé reçue : connexion bloquée.");
    pubInfo={n:j.n,e:j.e};return pubInfo;
  }catch(e){if(!$('fp').textContent.match(/[0-9a-f]{4} /))$('fp').textContent='Indisponible';$('err').textContent=e.message;return null;}}
  async function start(){const btn=$('go');btn.disabled=true;$('err').textContent='';try{
    if(typeof BigInt==='undefined')throw new Error('Ce navigateur ne prend pas en charge BigInt; mettez Chrome à jour.');
    if(!crypto||!crypto.getRandomValues)throw new Error('Générateur aléatoire indisponible dans ce navigateur.');
    const code=$('code').value.trim();if(!/^[0-9]{6}$/.test(code))throw new Error("Saisissez le code à 6 chiffres affiché dans le terminal du PC.");
    const pub=pubInfo||await loadFingerprint();if(!pub)throw new Error($('err').textContent||'Clé publique indisponible');
    const aesBits=parseInt($('aesBits').value,10)===128?128:256;
    key=randomBytes(aesBits/8);const wrapped=rsaOaepEncrypt(pub.n,pub.e,concatBytes(key,utf8(code)));
    const r=await fetch('/key',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({wrapped_key:toB64(wrapped)})});
    if(!r.ok){const t=await r.text();throw new Error('Échange refusé : '+t);}
    const j=await r.json();gen=j.generation;after=0;
    const name=$('name').value.trim()||'Téléphone';chat=makeChat(key,name);$('info').textContent=`RSA-OAEP/SHA-256 · AES-${aesBits}-GCM · ±24 h`;
    $('setup').classList.remove('on');$('chat').classList.add('on');addSys('Session établie : clé AES échangée via RSA-OAEP, appareil authentifié par le code. Les messages sont chiffrés sur cet appareil.');running=true;pollLoop();$('msg').focus();
  }catch(e){key=null;$('err').textContent=e.message;btn.disabled=false;}}
  async function pollLoop(){while(running){try{const r=await fetch('/poll?after='+after+'&gen='+gen,{cache:'no-store'});if(r.status===410){running=false;status(false);addSys('Session remplacée : un autre appareil s\'est connecté au PC. Rechargez la page pour vous reconnecter.');return;}if(!r.ok)throw new Error('HTTP '+r.status);const j=await r.json();after=j.next;status(true);for(const f of j.frames){try{const m=chat.open(fromB64(f));if(m)addMsg(false,m.n,m.t,m.ts);}catch(e){addSys('Message ignoré : '+e.message);}}}catch(e){status(false);await new Promise(res=>setTimeout(res,1500));}}}
  async function send(){const t=$('msg').value.trim();if(!t||!chat)return;$('msg').value='';try{const frame=chat.seal(t);addMsg(true,'Moi',t,Date.now());const r=await fetch('/send?gen='+gen,{method:'POST',headers:{'Content-Type':'text/plain'},body:toB64(frame)});if(r.status===410){running=false;status(false);throw new Error('session remplacée par un autre appareil');}if(!r.ok)throw new Error('HTTP '+r.status);}catch(e){addSys('Envoi impossible : '+e.message);}}
  $('go').addEventListener('click',start);$('send').addEventListener('click',send);$('msg').addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();send();}});
  $('quit').addEventListener('click',()=>{running=false;key=null;chat=null;location.reload();});loadFingerprint();
})();
</script>
</body></html>'''


# ---------------------------------------------------------------------
# Chat Python: AES-GCM ecrit a la main (voir plus haut)
# ---------------------------------------------------------------------
class Chat:
    def __init__(self, key: bytes, name: str):
        if len(key) not in AES_KEY_SIZES:
            raise ValueError("La cle de session doit faire 16 octets (AES-128) ou 32 octets (AES-256)")
        self.aes = AESGCM(key)
        self.bits = len(key) * 8
        self.name = name
        self.sid = os.urandom(8)
        self.seq = 0
        self.seen = {}
        self.lock = threading.Lock()

    def seal(self, text: str) -> bytes:
        with self.lock:
            if self.seq >= 0xFFFFFFFF:
                raise ValueError("Limite de messages atteinte; reconnectez le telephone")
            nonce = self.sid + struct.pack(">I", self.seq)
            self.seq += 1
            plain = json.dumps(
                {"ts": int(time.time() * 1000), "n": self.name, "t": text},
                ensure_ascii=False,
                separators=(",", ":"),
            ).encode("utf-8")
            return nonce + self.aes.encrypt(nonce, plain, AAD)

    def open(self, frame: bytes):
        if len(frame) < 29:
            raise ValueError("trame trop courte")
        nonce = frame[:12]
        with self.lock:
            if nonce[:8] == self.sid:
                return None
            try:
                plain = self.aes.decrypt(nonce, frame[12:], AAD)
            except InvalidTag as exc:
                raise ValueError("authentification GCM echouee (cle ou message incorrect)") from exc
            try:
                msg = json.loads(plain.decode("utf-8"))
                if not isinstance(msg.get("t"), str) or not isinstance(msg.get("ts"), (int, float)):
                    raise ValueError
            except (UnicodeDecodeError, ValueError, TypeError, AttributeError):
                raise ValueError("contenu invalide")
            now_ms = time.time() * 1000
            if abs(now_ms - msg["ts"]) > MAX_AGE_MS:
                raise ValueError("message hors de la fenetre de 24 h (horloge/rejeu ?)")
            if nonce in self.seen:
                raise ValueError("message rejoue")
            self.seen[nonce] = msg["ts"]
            if len(self.seen) > 2000:
                self.seen = {k: v for k, v in self.seen.items() if abs(now_ms - v) <= MAX_AGE_MS}
            return {"n": str(msg.get("n", "?")), "t": msg["t"], "ts": msg["ts"]}


class MessageLog:
    """Journal des trames chiffrees. `epoch` change a chaque nouvelle session (nouvelle cle);
    les curseurs (`after` = index de la prochaine trame a lire) ne valent que pour une epoch."""

    def __init__(self, cap=500):
        self.cond = threading.Condition()
        self.frames = []
        self.base = 0
        self.cap = cap
        self.epoch = 0

    def reset(self):
        with self.cond:
            self.frames.clear()
            self.base = 0
            self.epoch += 1
            self.cond.notify_all()
            return self.epoch

    def end(self):
        return self.base + len(self.frames)

    def add(self, frame, epoch=None):
        with self.cond:
            if epoch is not None and epoch != self.epoch:
                return False
            self.frames.append(frame)
            if len(self.frames) > self.cap:
                drop = len(self.frames) - self.cap
                del self.frames[:drop]
                self.base += drop
            self.cond.notify_all()
            return True

    def wait(self, after, epoch, timeout=20.0):
        """Retourne (epoch_courante, prochain_index, trames).
        Si l'epoch du demandeur est perimee (nouvelle session), retourne (epoch, 0, []):
        le demandeur repart alors du debut du nouveau journal et ne perd aucun message."""
        with self.cond:
            if epoch != self.epoch:
                return self.epoch, 0, []
            if after < 0 or after > self.end():
                after = 0
            deadline = time.time() + timeout
            while after >= self.end() and epoch == self.epoch:
                left = deadline - time.time()
                if left <= 0:
                    break
                self.cond.wait(left)
            if epoch != self.epoch:
                return self.epoch, 0, []
            start = max(after, self.base)
            return self.epoch, self.end(), self.frames[start - self.base:]


class Pairing:
    """Code d'appairage a 6 chiffres, affiche sur le PC, saisi sur le telephone.
    MAX_CODE_TRIES echecs au total => verrouille jusqu'a new() (commande /code)."""

    def __init__(self):
        self.lock = threading.Lock()
        self.new()

    def new(self):
        with self.lock:
            self.code = f"{secrets.randbelow(10 ** CODE_LEN):0{CODE_LEN}d}"
            self.fails = 0
            return self.code

    def locked(self):
        with self.lock:
            return self.fails >= MAX_CODE_TRIES

    def check(self, candidate: bytes):
        """Retourne (statut, essais_restants); statut = 'ok' | 'bad' | 'locked'."""
        with self.lock:
            if self.fails >= MAX_CODE_TRIES:
                return "locked", 0
            if hmac.compare_digest(candidate, self.code.encode("ascii")):
                return "ok", MAX_CODE_TRIES - self.fails
            self.fails += 1
            return "bad", MAX_CODE_TRIES - self.fails


class SessionState:
    def __init__(self, log, name):
        self.log = log
        self.name = name
        self.lock = threading.RLock()
        self.chat = None
        self.generation = 0

    def set_key(self, key):
        with self.lock:
            self.chat = Chat(key, self.name)
            self.generation = self.log.reset()
            return self.generation

    def ready(self):
        with self.lock:
            return self.chat is not None

    def send(self, text):
        """Chiffre et publie un message du PC (atomique vis-a-vis d'un changement de session)."""
        with self.lock:
            if self.chat is None:
                raise RuntimeError("En attente de la connexion du telephone")
            return self.log.add(self.chat.seal(text), self.generation)

    def open(self, frame, epoch):
        with self.lock:
            if self.chat is None:
                raise RuntimeError("Aucune session AES active")
            if epoch != self.generation:
                return None  # trame d'une ancienne session
            return self.chat.open(frame)


# ---------------------------------------------------------------------
# HTTP server + RSA key exchange
# ---------------------------------------------------------------------
def make_handler(log, session, pairing, private_key, public_info, notify):
    class Handler(BaseHTTPRequestHandler):
        server_version = "SecureChat-HTTP-LAN/3.0"

        def log_message(self, fmt, *args):
            # Ne pas journaliser le contenu des messages.
            pass

        def reply(self, code, body=b"", ctype="text/plain; charset=utf-8"):
            try:
                self.send_response(code)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "no-store")
                self.send_header("X-Content-Type-Options", "nosniff")
                self.send_header("Referrer-Policy", "no-referrer")
                if ctype.startswith("text/html"):
                    self.send_header(
                        "Content-Security-Policy",
                        "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; form-action 'none'",
                    )
                self.end_headers()
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionError):
                pass

        def read_body(self, limit=100_000):
            try:
                n = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                raise ValueError("Content-Length invalide")
            if not 0 < n <= limit:
                raise ValueError("taille de requete invalide")
            return self.rfile.read(n)

        def query_gen(self, query):
            try:
                return int(parse_qs(query).get("gen", [""])[0])
            except ValueError:
                return None

        def do_GET(self):
            url = urlparse(self.path)
            if url.path == "/":
                return self.reply(200, PAGE.encode("utf-8"), "text/html; charset=utf-8")
            if url.path == "/public-key":
                body = json.dumps(public_info, separators=(",", ":")).encode("utf-8")
                return self.reply(200, body, "application/json; charset=utf-8")
            if url.path == "/poll":
                if not session.ready():
                    return self.reply(409, b"session non etablie")
                gen = self.query_gen(url.query)
                if gen != session.generation:
                    return self.reply(410, b"session remplacee")
                try:
                    after = int(parse_qs(url.query).get("after", ["0"])[0])
                except ValueError:
                    return self.reply(400, b"parametre after invalide")
                epoch, nxt, frames = log.wait(after, gen)
                if epoch != gen:
                    return self.reply(410, b"session remplacee")
                body = json.dumps({"next": nxt, "frames": [base64.b64encode(f).decode("ascii") for f in frames]}).encode("utf-8")
                return self.reply(200, body, "application/json; charset=utf-8")
            return self.reply(404, b"introuvable")

        def do_POST(self):
            url = urlparse(self.path)
            path = url.path
            if path == "/key":
                ip = self.client_address[0]
                if pairing.locked():
                    return self.reply(423, b"appairage verrouille : tapez /code sur le PC pour obtenir un nouveau code")
                try:
                    raw = self.read_body(10_000)
                    obj = json.loads(raw.decode("utf-8"))
                    wrapped = base64.b64decode(obj["wrapped_key"], validate=True)
                    if len(wrapped) != (private_key.key_size + 7) // 8:
                        raise ValueError("taille de cle RSA chiffree incorrecte")
                    plain = private_key.decrypt_oaep(wrapped)
                except Exception:
                    return self.reply(400, b"echange RSA impossible")
                # plain = cle AES (16 ou 32 octets) || code d'appairage (6 chiffres ASCII)
                if len(plain) <= CODE_LEN:
                    return self.reply(400, b"echange RSA invalide")
                key, code = plain[:-CODE_LEN], plain[-CODE_LEN:]
                status, left = pairing.check(code)
                if status == "ok" and len(key) in AES_KEY_SIZES:
                    aes_bits = len(key) * 8
                    reconnect = session.generation > 0
                    generation = session.set_key(key)
                    notify(
                        f"[session] Telephone {'reconnecte' if reconnect else 'connecte'} depuis {ip} "
                        f"(session {generation}, AES-{aes_bits}-GCM). Vous pouvez ecrire."
                    )
                    body = json.dumps({"ok": True, "generation": generation, "aes_bits": aes_bits}).encode("utf-8")
                    return self.reply(200, body, "application/json; charset=utf-8")
                if status == "ok":  # code juste mais cle de mauvaise taille
                    return self.reply(400, b"cle AES invalide")
                if status == "locked":
                    return self.reply(423, b"appairage verrouille : tapez /code sur le PC pour obtenir un nouveau code")
                msg = f"[alerte] Code d'appairage incorrect depuis {ip} ({MAX_CODE_TRIES - left}/{MAX_CODE_TRIES})."
                if left == 0:
                    msg += " Appairage verrouille : tapez /code pour generer un nouveau code."
                notify(msg)
                if left == 0:
                    return self.reply(423, b"code incorrect; appairage verrouille")
                return self.reply(403, f"code incorrect ({left} essai(s) restant(s))".encode("utf-8"))

            if path == "/send":
                if not session.ready():
                    return self.reply(409, b"session non etablie")
                gen = self.query_gen(url.query)
                if gen != session.generation:
                    return self.reply(410, b"session remplacee")
                try:
                    raw = self.read_body(MAX_FRAME * 2)
                    frame = base64.b64decode(raw, validate=True)
                except Exception as exc:
                    return self.reply(400, ("trame invalide : " + str(exc)).encode("utf-8"))
                if not 29 <= len(frame) <= MAX_FRAME:
                    return self.reply(400, b"taille de trame invalide")
                if not log.add(frame, gen):
                    return self.reply(410, b"session remplacee")
                return self.reply(200, b'{"ok":true}', "application/json; charset=utf-8")

            return self.reply(404, b"introuvable")

    return Handler


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def local_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "IP_DU_PC"


def fingerprint(public_key):
    der = public_key.public_der()
    return hashlib.sha256(der).hexdigest()


def printer(session, log, emit):
    """Affiche les messages recus du telephone. Suit l'epoch du journal: apres une
    reconnexion (nouvelle cle), repart du debut du nouveau journal sans rien perdre."""
    epoch, after = -1, 0
    bad = 0
    last = 0.0
    while True:
        if not session.ready():
            time.sleep(0.25)
            continue
        epoch, after, frames = log.wait(after, epoch)
        for frame in frames:
            try:
                msg = session.open(frame, epoch)
            except (ValueError, RuntimeError) as exc:
                bad += 1
                if bad <= 3 or time.time() - last > 30:
                    last = time.time()
                    emit(None, f"[ignore] trame invalide : {exc}")
                continue
            if msg:
                emit(msg, None)


def build_server(host, port, name, notify, emit):
    """Cree le serveur (sans le lancer). Retourne un dict avec tous les composants."""
    # Nouvelle paire RSA a chaque demarrage; la cle privee reste en RAM sur le PC.
    private_key = generate_rsa(RSA_BITS)
    pub = private_key.public_key
    fp = fingerprint(private_key.public_key)
    public_info = {
        "n": format(pub.n, "x"),
        "e": format(pub.e, "x"),
        "bits": RSA_BITS,
        "fingerprint": fp,
    }
    log = MessageLog()
    session = SessionState(log, name)
    pairing = Pairing()
    srv = Server((host, port), make_handler(log, session, pairing, private_key, public_info, notify))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    threading.Thread(target=printer, args=(session, log, emit), daemon=True).start()
    return {"srv": srv, "log": log, "session": session, "pairing": pairing, "fp": fp, "public_info": public_info}


def run_server(port, name):
    lock = threading.Lock()

    def show(line):
        with lock:
            print(f"\r{line}\n> ", end="", flush=True)

    def emit(msg, text):
        if msg is None:
            show(text)
        else:
            hhmm = time.strftime("%H:%M", time.localtime(msg["ts"] / 1000))
            show(f"[{hhmm}] {msg['n']} : {msg['t']}")

    try:
        app = build_server(local_ip(), port, name, show, emit)
    except OSError as exc:
        raise SystemExit(f"Impossible d'ouvrir le port {port}: {exc}")
    srv, session, pairing, fp = app["srv"], app["session"], app["pairing"], app["fp"]

    print("=== SecureChat : RSA-OAEP + AES-128 / AES-256-GCM ===")
    print(f"RSA : {RSA_BITS} bits | OAEP : SHA-256 / MGF1-SHA-256")
    print("AES : 128 ou 256 bits (au choix sur le client) | GCM : etiquette 128 bits")
    print("Fenetre horodatage : +/- 24 heures | anti-rejeu : actif")
    print(f"Votre nom affiche : {name}")
    print("Empreinte SHA-256 de la cle publique RSA :")
    print(" ".join(fp[i:i + 4] for i in range(0, len(fp), 4)))
    print(f"Sur Android (meme Wi-Fi), ouvrez : http://{local_ip()}:{port}")
    print("1) Comparez l'empreinte affichee sur le telephone avec celle ci-dessus.")
    print(f"2) Saisissez ce code d'appairage sur le telephone : {pairing.code}")
    print(f"   ({MAX_CODE_TRIES} essais maximum ; /code = nouveau code ; /quit = quitter)\n")
    try:
        while True:
            text = input("> ")
            cmd = text.strip()
            if cmd == "/quit":
                break
            if cmd == "/code":
                print(f"Nouveau code d'appairage : {pairing.new()}")
                continue
            if cmd:
                try:
                    session.send(text)
                except RuntimeError:
                    print("[attente] Connectez d'abord le telephone dans Chrome.")
                except ValueError as exc:
                    print(f"[erreur] {exc}")
    except (KeyboardInterrupt, EOFError):
        pass
    finally:
        srv.shutdown()
        srv.server_close()


# ---------------------------------------------------------------------
# Test complet: echange reel via HTTP + attaques
# ---------------------------------------------------------------------
def selftest():
    """Demarre un vrai serveur local, joue un telephone (client Python) et des attaquants."""
    results = []

    def check(label, cond):
        results.append(cond)
        print(("OK    " if cond else "ECHEC ") + label)

    def http(method, base, path, data=None):
        req = urllib.request.Request(base + path, data=data, method=method)
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()

    def pair(base, pub, key, code):
        n, e = int(pub["n"], 16), int(pub["e"], 16)
        pk = RSAPublicKey(n, e)
        wrapped = pk.encrypt_oaep(key + code.encode())
        body = json.dumps({"wrapped_key": base64.b64encode(wrapped).decode()}).encode()
        st, resp = http("POST", base, "/key", body)
        gen = json.loads(resp)["generation"] if st == 200 else None
        return st, gen

    def poll(base, after, gen):
        st, resp = http("GET", base, f"/poll?after={after}&gen={gen}")
        if st != 200:
            return st, after, []
        j = json.loads(resp)
        return st, j["next"], [base64.b64decode(f) for f in j["frames"]]

    def send(base, chat, gen, text):
        return http("POST", base, f"/send?gen={gen}", base64.b64encode(chat.seal(text)))

    def until(cond, secs=5.0):
        end = time.time() + secs
        while time.time() < end:
            if cond():
                return True
            time.sleep(0.05)
        return False

    print("--- Primitives ---")
    for bits in (128, 256):
        key = os.urandom(bits // 8)
        nonce = os.urandom(12)
        assert AESGCM(key).decrypt(nonce, AESGCM(key).encrypt(nonce, b"x", AAD), AAD) == b"x"
        check(f"AES-{bits}-GCM chiffre/dechiffre", True)

    print("--- Serveur reel (127.0.0.1, port libre) ---")
    got, events = [], []
    app = build_server("127.0.0.1", 0, "Ordi-test", events.append, lambda m, t: got.append(m if m else t))
    base = f"http://127.0.0.1:{app['srv'].server_address[1]}"
    pairing, session = app["pairing"], app["session"]
    try:
        st, body = http("GET", base, "/public-key")
        pub = json.loads(body)
        pk = RSAPublicKey(int(pub["n"], 16), int(pub["e"], 16))
        check("empreinte annoncee = SHA-256 du DER de la cle servie", fingerprint(pk) == pub["fingerprint"])
        st, page = http("GET", base, "/")
        check("la page contient le champ code et la recalcul d'empreinte", b'id="code"' in page and b"spkiFingerprint" in page)
        check("la page n'annonce plus 30 minutes", b"30 min" not in page and b"24" in page)

        print("--- Authentification du telephone ---")
        st, _ = pair(base, pub, os.urandom(32), "000000" if pairing.code != "000000" else "111111")
        check("intrus avec mauvais code : refuse (403)", st == 403 and not session.ready())
        st, _ = http("POST", base, "/key", json.dumps({"wrapped_key": base64.b64encode(pk.encrypt_oaep(os.urandom(32))).decode()}).encode())
        check("intrus sans code (ancien protocole) : refuse", st in (403, 423) and not session.ready())
        phone_key_128 = os.urandom(16)
        st128, gen128 = pair(base, pub, phone_key_128, pairing.code)
        phone128 = Chat(phone_key_128, "Tel-128")
        send(base, phone128, gen128, "msg aes-128")
        ok128 = st128 == 200 and session.ready() and session.chat.bits == 128 and until(
            lambda: any(isinstance(m, dict) and m["t"] == "msg aes-128" for m in got)
        )
        check("appairage + echange AES-128-GCM : accepte", ok128)
        phone_key = os.urandom(32)
        st, gen = pair(base, pub, phone_key, pairing.code)
        check("vrai telephone AES-256 avec le bon code : accepte", st == 200 and session.ready() and session.chat.bits == 256)
        check("message 'telephone connecte' affiche sur le PC", any("connecte" in e and "127.0.0.1" in e for e in events))
        phone = Chat(phone_key, "Telephone")

        st, _ = pair(base, pub, os.urandom(32), "999999" if pairing.code != "999999" else "888888")
        check("intrus apres appairage (code faux, verrou atteint) : refuse", st in (403, 423))
        st, nxt, _ = poll(base, 0, gen)
        check("la session du vrai telephone n'est pas remplacee", st == 200)

        print("--- Messages ---")
        st, _ = send(base, phone, gen, "salut \u00e9\u00e8 \U0001F600")
        check("telephone -> PC (accents + emoji)", st == 200 and until(lambda: any(isinstance(m, dict) and m["t"] == "salut \u00e9\u00e8 \U0001F600" for m in got)))
        check("le PC affiche le nom du telephone", any(isinstance(m, dict) and m["n"] == "Telephone" for m in got))
        check("send() PC", session.send("bonjour du PC"))
        st, nxt, frames = poll(base, 0, gen)
        opened = [phone.open(f) for f in frames]
        check("PC -> telephone, avec l'option --nom", any(m and m["t"] == "bonjour du PC" and m["n"] == "Ordi-test" for m in opened))

        print("--- Verrouillage ---")
        old = pairing.code
        pairing.new()
        bad = "123456" if pairing.code != "123456" else "654321"
        codes = [pair(base, pub, os.urandom(32), bad)[0] for _ in range(3)]
        check("3 mauvais codes -> verrouillage (403, 403, 423)", codes == [403, 403, 423])
        st, _ = pair(base, pub, os.urandom(32), pairing.code)
        check("le bon code est refuse tant que c'est verrouille", st == 423)
        pairing.new()
        st, _ = pair(base, pub, os.urandom(32), pairing.code)
        check("/code (nouveau code) deverrouille", st == 200)
        # on repart sur une session propre pour la suite
        phone_key = os.urandom(32)
        st, gen_old = pair(base, pub, phone_key, pairing.code)
        phone_old = Chat(phone_key, "Telephone")

        print("--- Reconnexion (rechargement de la page du telephone) ---")
        for i in range(4):  # le journal avance: le curseur de l'afficheur PC est > 0
            send(base, phone_old, gen_old, f"avant {i}")
        until(lambda: sum(1 for m in got if isinstance(m, dict) and m["t"].startswith("avant")) == 4)
        phone_key2 = os.urandom(32)
        st, gen_new = pair(base, pub, phone_key2, pairing.code)
        phone_new = Chat(phone_key2, "Telephone")
        check("reconnexion acceptee, nouvelle session", st == 200 and gen_new != gen_old)
        check("message 'reconnecte' affiche sur le PC", any("reconnecte" in e for e in events))
        for i in range(2):
            send(base, phone_new, gen_new, f"apres {i}")
        ok = until(lambda: sum(1 for m in got if isinstance(m, dict) and m["t"].startswith("apres")) == 2)
        check("les 2 premiers messages apres reconnexion sont affiches (bug corrige)", ok)
        st, _, _ = poll(base, 0, gen_old)
        check("l'ancienne page recoit 'session remplacee' (410), pas un silence", st == 410)
        st, _ = send(base, phone_old, gen_old, "fantome")
        check("l'ancienne page ne peut plus envoyer (410)", st == 410)
        session.send("retour")
        st, _, frames = poll(base, 0, gen_new)
        check("PC -> telephone fonctionne apres reconnexion", any((m := phone_new.open(f)) and m["t"] == "retour" for f in frames))

        print("--- Fenetre d'horodatage (24 h) et rejeu ---")
        aes = AESGCM(phone_key2)

        def forged(age_ms, seq):
            nonce = os.urandom(8) + struct.pack(">I", seq)
            plain = json.dumps({"ts": int(time.time() * 1000) - age_ms, "n": "T", "t": "x"}).encode()
            return nonce + aes.encrypt(nonce, plain, AAD)

        pc_chat = session.chat
        f1 = forged(23 * 3600 * 1000, 1)
        check("message de 23 h : accepte", pc_chat.open(f1) is not None)
        try:
            pc_chat.open(f1)
            check("rejeu du meme message : refuse", False)
        except ValueError as e:
            check("rejeu du meme message : refuse", "rejoue" in str(e))
        try:
            pc_chat.open(forged(25 * 3600 * 1000, 2))
            check("message de 25 h : refuse", False)
        except ValueError:
            check("message de 25 h : refuse", True)
    finally:
        app["srv"].shutdown()
        app["srv"].server_close()

    print()
    if all(results):
        print(f"Tous les tests sont reussis ({len(results)}).")
    else:
        print(f"{results.count(False)} test(s) en echec sur {len(results)}.")
        sys.exit(1)


def main():
    parser = argparse.ArgumentParser(description="SecureChat Android Chrome <-> PC : RSA-3072-OAEP + AES-128/256-GCM")
    sub = parser.add_subparsers(dest="mode", required=True)
    s = sub.add_parser("serveur", help="lancer le serveur PC")
    s.add_argument("--port", type=int, default=5000)
    s.add_argument("--nom", default="PC")
    sub.add_parser("test", help="test complet : serveur local, appairage, reconnexion, attaques")
    args = parser.parse_args()
    if args.mode == "serveur":
        run_server(args.port, args.nom.strip()[:30] or "PC")
    else:
        selftest()


if __name__ == "__main__":
    main()