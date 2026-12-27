# Formalization of Erdős–Straus Conjecture Modular Families in Lean 4

![Lean 4](https://shields.io)
![Mathlib](https://shields.io)
![Sorry Count](https://shields.io)

A `sorry`-free, machine-verified **Lean 4** (`Mathlib`) formalization of modular certificate reduction, Chinese Remainder Theorem (CRT) congruence combinators, and infinite parametric families for the **Erdős–Straus Conjecture**:

\[\forall n \ge 2,\ \exists x, y, z \in \mathbb{N}^+ \quad \text{such that} \quad \frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}\]

---

## 1. Scope & Precision Statement

To maintain strict mathematical rigor, this repository separates **formally verified theorems** from **empirical computational benchmarks**:

* **Formally Verified (100% Machine-Checked in Lean 4):**
  * **General Algebraic Splitting (`es_split`, `es_of_dvd`):** Any positive natural number \(p\) admitting \(u, v \in \mathbb{N}^+\) such that \(4uv \mid (p + u + v)\) satisfies `ES p` (primality of \(p\) is not required).
  * **Canonical Pair Reduction (`es_of_pair`):** Any positive \(p\) satisfying \(p \equiv 4uv - (u + v) \pmod{4uv}\) yields an explicit Egyptian fraction decomposition with denominators \(x = uvc\), \(y = pvc\), and \(z = puc\), where \(c = \frac{p + u + v}{4uv}\).
  * **Infinite Parametric Family (`es_one_two_q`):** Any positive \(p \equiv 1 \pmod 8\) for which \(p + 1\) has a divisor \(q \equiv 3 \pmod 4\) (prime or composite) satisfies `ES p` via \((u, v) = (1, 2q)\).
  * **Master Congruence Theorems (`es_mod8_nonres13`, `es_mod8_mod13_10_v2`):** Formally proves `ES p` for \(14\) specific congruence classes modulo \(4uv\) (combining \(6\) classes for non-quadratic residues mod \(13\) and \(8\) classes within \(p \equiv 49 \pmod{104}\)).
* **Empirical Computational Coverage (Verified via Python, Not Formalized as Asymptotic Density):**
  * Within the residue class \(p \equiv 49 \pmod{104}\) (i.e., \(p \equiv 1 \pmod 8\) and \(p \equiv 10 \pmod{13}\)), the \(8\) canonical pairs in `es_mod8_mod13_10_v2` cover **\(84.1\%\)** (\(22,187\) out of \(26,382\)) of all primes \(p < 2 \cdot 10^7\).
  * In the same range, the infinite family `es_one_two_q` independently covers **\(76.1\%\)** of primes, leaving out primes where every prime factor of \((p + 1)/2\) is \(\equiv 1 \pmod 4\) (e.g., \(p = 673\), which is explicitly solved by the canonical pair \((2, 5)\)).

---

## 2. Architecture & Formalized Theorems (`ErdosStraus.lean`)

| Component | Lean Identifier | Mathematical Role |
| :--- | :--- | :--- |
| **Target Predicate** | `ES (p : ℕ)` | Existential statement \(\exists x, y, z > 0,\ (4 : \mathbb{Q})/p = 1/x + 1/y + 1/z\). |
| **Divisibility Bridge** | `es_of_dvd` | Proves \(4uv \mid (p + u + v) \implies \text{ES } p\) for \(p, u, v > 0\). |
| **Canonical Pair** | `es_of_pair` | Specializes `es_of_dvd` to \(p \equiv 4uv - (u + v) \pmod{4uv}\). |
| **CRT Combinators** | `crt2`, `crt3`, `crt4` | Combines coprime congruences via `Nat.ModEq` to prevent `omega` blowup on large moduli. |
| **Infinite Family** | `es_one_two_q` | Proves \(p \equiv 1 \pmod 8 \land q \equiv 3 \pmod 4 \land q \mid (p + 1) \implies \text{ES } p\). |
| **Master Theorems** | `es_mod8_nonres13`<br>`es_mod8_mod13_10_v2` | Dispatches \(14\) verified `(u, v)` certificates across mod-\(13\) residue sub-classes. |

---

## 3. Verified Examples

```lean
-- Smallest instance of the mod-13 non-residue escape route: 4/89 = 1/26 + 1/1157 + 1/178
example : ES 89 := es_mod8_nonres13 (by norm_num) (by norm_num) (Or.inl (by norm_num))

-- Stubborn prime escaping (1, 2q) since (673+1)/2 = 337 ≡ 1 (mod 4), solved via (u,v) = (2,5)
example : ES 673 := es_mod8_mod13_10_v2 (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))

-- Golden certificate class mod 168 via (u,v) = (2,21), covering 3169, 7537, 9721, 20641
example : ES 3169 := es_mod8_mod13_10_v2 (by norm_num) (by norm_num)
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)))))
```

---

## 4. Verification

All definitions and proofs in `ErdosStraus.lean` (`202` lines) compile with **0 errors, 0 warnings, and 0 `sorry` axioms** against `Mathlib`. The file can be verified directly in the browser via **[Lean 4 Web](https://lean-lang.org)**.

---

## 5. Research Roadmap

- [x] **Phases 1–2:** Canonical `(u, v)` certificate reduction & `Nat.ModEq` CRT combinators.
- [x] **Phases 3–4:** Infinite `(1, 2q)` family & $84.1\%$ prime coverage ($< 2 \cdot 10^7$) of $p \equiv 49 \pmod{104}$, including $p = 673$.
- [ ] **Phase 5 (Next):** Formalizing the **Complete Reduction Theorem** to the six Mordell quadratic residue classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$ and exploring dynamic Elsholtz–Tao parametric representations.

---

## 6. Methodology

Developed through an iterative, human-orchestrated **multi-AI formalization workflow** (combining **Claude**, **ChatGPT**, and **Gemini**), using the Lean 4 kernel as an uncompromising formal referee at every step.



