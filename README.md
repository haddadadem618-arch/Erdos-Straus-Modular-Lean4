# Formalization of Erdős–Straus Conjecture Modular Families in Lean 4

This repository contains a `sorry`-free, machine-verified **Lean 4** (`Mathlib`) formalization of modular certificate methods and infinite families for the **Erdős–Straus Conjecture**:

$$\frac{4}{p} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$$

## Key Highlights
- **Canonical `(u, v)` Certificate Reduction (`es_of_pair`):** Reduces modular splitting identities to simple positive integer pairs `(u, v)` where $M = 4uv$ and $r = 4uv - (u + v)$.
- **Fast CRT Congruence Engine (`crt2`, `crt3`, `crt4`):** Uses `Nat.ModEq` and coprimality to combine modular constraints instantly without `omega` timeouts.
- **Infinite Modular Family (`es_one_two_q`):** Formally proves that for $p \equiv 1 \pmod 8$, any divisor $q \equiv 3 \pmod 4$ of $p + 1$ yields a valid solution via $(u, v) = (1, 2q)$, covering **76.1%** of primes in $p \equiv 49 \pmod{104}$.
- **14 Verified Canonical Pairs (`all_pairs`):** Covers all non-quadratic residues modulo 13 (under $p \equiv 1 \pmod 8$) and **84.1%** of primes in the quadratic residue class $p \equiv 49 \pmod{104}$ (including stubborn cases such as $p = 673$ and $p = 3169$).

## Files
- `ErdosStraus.lean`: Complete, self-contained formalization and verification examples (`ES 89`, `ES 673`, `ES 3169`).

## Verification
All theorems in `ErdosStraus.lean` compile cleanly with **0 errors and 0 warnings** against `Mathlib` (verifiable directly via [Lean 4 Web](https://lean-lang.org)).

## Methodology
Developed through an iterative human-orchestrated multi-AI formalization workflow (combining Claude, ChatGPT, and Gemini) with strict automated verification at every step.

