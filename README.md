# Formalization of Erdős–Straus Conjecture Modular Families in Lean 4

![Lean 4](https://shields.io)
![Mathlib](https://shields.io)
![Sorry Count](https://shields.io)

A `sorry`-free, machine-verified **Lean 4** (`Mathlib`) formalization of modular certificate methods, Chinese Remainder Theorem (CRT) congruence engines, and infinite parametric families for the **Erdős–Straus Conjecture**:

\[\frac{4}{p} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z} \quad (x, y, z \in \mathbb{N}^+)\]

---

## Overview & Core Architecture

Instead of proving individual modular identities with repetitive algebraic scripts, this repository establishes a **reusable formal certificate engine** in Lean 4:

1. **Canonical `(u, v)` Reduction (`es_of_pair`):**
   Proves that any positive integer pair (u, v) satisfying \(p \equiv 4uv - (u + v) \pmod{4uv}\) immediately yields a valid Erdős–Straus decomposition via \(4uv \mid (p + u + v)\).
2. **Fast CRT Congruence Engine (`crt2`, `crt3`, `crt4`):**
   Bypasses `omega` tactic timeouts on large moduli by combining coprime congruences directly through `Nat.ModEq` and `Nat.modEq_and_modEq_iff_modEq_mul`.
3. **Infinite Modular Family (`es_one_two_q`):**
   Formally proves that for any \(p \equiv 1 \pmod 8\), if p + 1 admits a divisor \(q \equiv 3 \pmod 4\) (prime or composite), then (u, v) = (1, 2q) solves 4/p.
4. **14 Verified Canonical Pairs (`all_pairs`):**
   - Covers all non-quadratic residues modulo 13 under \(p \equiv 1 \pmod 8\) (`es_mod8_nonres13`).
   - Covers **84.1%** of primes in the quadratic residue class \(p \equiv 49 \pmod{104}\) (empirically verified across all 26,382 primes < 2 ⋅ 10⁷), including stubborn cases escaping the (1, 2q) family such as p = 673 and p = 3169 (`es_mod8_mod13_10_v2`).

---

## Code Preview

Once the engine is imported, proving specific instances or entire residue classes takes a single line:

```lean
-- Verifying p = 89 (mod-13 non-residue escape route)
example : ES 89 := es_mod8_nonres13 (by norm_num) (by norm_num) (Or.inl (by norm_num))

-- Verifying p = 673 (stubborn prime escaping the (1, 2q) infinite family)
example : ES 673 := es_mod8_mod13_10_v2 (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))

-- Verifying p = 3169 (golden certificate class mod 168)
example : ES 3169 := es_mod8_mod13_10_v2 (by norm_num) (by norm_num)
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)))))
```

---

## Repository Structure

| File | Description |
| :--- | :--- |
| `ErdosStraus.lean` | Complete formalization (`202` lines): algebraic splitting lemmas, CRT combinators, infinite family `es_one_two_q`, 14-pair master table, and verified examples. |
| `README.md` | Project documentation, mathematical summary, and research roadmap. |

---

## Verification

All theorems in `ErdosStraus.lean` compile cleanly with **0 errors and 0 warnings** against `Mathlib`. You can verify the entire file directly in your browser without local installation using **[Lean 4 Web](https://lean-lang.org)**.

---

## Research Roadmap

- [x] **Phases 1–2:** Canonical `(u, v)` certificate engine & `Nat.ModEq` CRT combinators.
- [x] **Phases 3–4:** Infinite `(1, 2q)` family & 84.1% coverage of $p \equiv 49 \pmod{104}$ (solving $p = 673$).
- [ ] **Phase 5 (In Progress):** Formalizing the **Complete Reduction Theorem** to the six Mordell residue classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$ and exploring dynamic Elsholtz–Tao parametric identities.

---

## Methodology

Developed through an iterative, human-orchestrated **multi-AI formalization workflow** (combining **Claude**, **ChatGPT**, and **Gemini**), where Lean 4 serves as the strict automated referee at every step.


