-- Prove2me | solution 2 for KissingNumber.kissing_number_eight
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T20:01:28.222402+00:00
-- url     : https://prove2.me/submissions/da3fa3a4-f029-4bfe-89e0-4e5bbf15e9df

/-
Adapted from Alejandro Zarco and Claude Opus 5.5, The kissing number in dimension 8 is
240: a Lean 4 formalisation of the two-point bound (Apache-2.0).
https://github.com/alejandrozarco/kissing-number-8/tree/2ada7108fbcd802e16f80225fd3b1000c1b12188
https://doi.org/10.5281/zenodo.23368500

This port assembles the upper-bound modules into one Lean source for Prove2Me.
The mathematical bound is due independently to V. I. Levenshtein and to
A. M. Odlyzko and N. J. A. Sloane (1979).
-/
import Definitions.hex_77.hex_0a.Def_KissingNumber
import Theorems.hex_09.hex_34.Thm_LefebvreVariations_kissing_number_eight_lower

set_option autoImplicit false

/- Source: lean/Kissing8/Kernel.lean -/

/-!
# Solid Gegenbauer kernels and positive semidefiniteness, one dimension at a time

The two-point (Delsarte) bound in `ℝ⁸` needs, for `k ≤ 6`, that the Gegenbauer kernel of the sphere `S⁷` is positive
semidefinite: `∑ i j, cᵢ cⱼ C_k(⟪xᵢ, xⱼ⟫) ≥ 0` for unit vectors `xᵢ`. This file sets up the induction on the dimension
that proves it.

* `Zg d k s p q`: the `k!`-scaled solid Gegenbauer kernel of `ℝ^d` (`d ≥ 3`) in `s = ⟪x, x'⟫`, `p = ‖x‖²`,
  `q = ‖x'‖²`, by its three-term recursion. On unit vectors (`p = q = 1`) it is `k!` times the Gegenbauer polynomial
  `C_k^{(d-2)/2}(s)`.
* `Zc m s p q`: the solid Chebyshev kernel of `ℝ²`, `Re((y₀ + i y₁)^m (y₀' - i y₁')^m)` (`Zc_eq_re`).
* `PSD d Z`: the kernel `Z` is positive semidefinite on all finite families of vectors of `ℝ^d` (coordinates
  `Fin d → ℝ`, inner product `dot`).
* `psd_Zc`: the base case in `ℝ²`, a squared modulus.
* `psd_step`: if a kernel of `ℝ^(d+1)` splits, along the first coordinate, as a nonnegative combination of products
  `B(a) B(a') Z_m(y, y')` with kernels `Z_m` that are positive semidefinite on `ℝ^d`, then it is positive
  semidefinite on `ℝ^(d+1)`. The splittings themselves are the generated identities `Kissing8.Addition3` …
  `Kissing8.Addition8`.
-/

namespace Kissing8

open Finset

/-- The `k!`-scaled solid Gegenbauer kernel of `ℝ^d` (`d ≥ 3`) in `s = ⟪x, x'⟫`, `p = ‖x‖²`, `q = ‖x'‖²`. -/
noncomputable def Zg (d : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, s, _, _ => ((d : ℝ) - 2) * s
  | k + 2, s, p, q => (2 * (k : ℝ) + d) * s * Zg d (k + 1) s p q
      - ((k : ℝ) + 1) * ((k : ℝ) + d - 2) * (p * q) * Zg d k s p q

/-- The solid Chebyshev kernel of `ℝ²` in `s = ⟪y, y'⟫`, `p = ‖y‖²`, `q = ‖y'‖²`. -/
noncomputable def Zc : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, s, _, _ => s
  | m + 2, s, p, q => 2 * s * Zc (m + 1) s p q - (p * q) * Zc m s p q

/-- The standard inner product of coordinate vectors. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ l, u l * v l

/-- `Z` is a positive semidefinite kernel on `ℝ^d`: for all vectors `yᵢ` and weights `cᵢ`,
`∑ i j, cᵢ cⱼ Z(⟪yᵢ, yⱼ⟫, ‖yᵢ‖², ‖yⱼ‖²) ≥ 0`. -/
def PSD (d : ℕ) (Z : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (y : Fin n → Fin d → ℝ) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * Z (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j))

theorem dot_succ {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    dot u v = u 0 * v 0 + dot (Fin.tail u) (Fin.tail v) := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]

/-- The Chebyshev kernel is the real part of `(z z̄')^m`. -/
theorem Zc_eq_re (m : ℕ) (z z' : ℂ) :
    Zc m (z * (starRingEnd ℂ) z').re (Complex.normSq z) (Complex.normSq z') =
      ((z * (starRingEnd ℂ) z') ^ m).re := by
  set w := z * (starRingEnd ℂ) z' with hw
  have hn : Complex.normSq z * Complex.normSq z' = Complex.normSq w := by
    simp [hw, Complex.normSq_mul, Complex.normSq_conj]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [Zc]
    | 1 => simp [Zc]
    | m + 2 =>
      have h2 : w ^ 2 = ((2 * w.re : ℝ) : ℂ) * w - ((Complex.normSq w : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [pow_two, Complex.normSq_apply] <;> ring
      have key : w ^ (m + 2) = ((2 * w.re : ℝ) : ℂ) * w ^ (m + 1) - ((Complex.normSq w : ℝ) : ℂ) * w ^ m := by
        calc w ^ (m + 2) = w ^ 2 * w ^ m := by ring
          _ = _ := by rw [h2]; ring
      rw [Zc, ih (m + 1) (by omega), ih m (by omega), hn, key, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]

/-- Base case: the Chebyshev kernels are positive semidefinite on `ℝ²`. -/
theorem psd_Zc (m : ℕ) : PSD 2 (Zc m) := by
  intro n y c
  let z : Fin n → ℂ := fun i => ⟨y i 0, y i 1⟩
  let u : Fin n → ℂ := fun i => (c i : ℂ) * z i ^ m
  have hdot : ∀ i j, dot (y i) (y j) = (z i * (starRingEnd ℂ) (z j)).re := by
    intro i j
    simp [dot, Fin.sum_univ_two, z, Complex.mul_re]
  have hns : ∀ i, dot (y i) (y i) = Complex.normSq (z i) := by
    intro i
    simp [dot, Fin.sum_univ_two, z, Complex.normSq_apply]
  have hterm : ∀ i j, c i * c j * Zc m (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j)) =
      (u i * (starRingEnd ℂ) (u j)).re := by
    intro i j
    rw [hdot, hns, hns, Zc_eq_re]
    simp only [u, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
    rw [show (c i : ℂ) * z i ^ m * ((c j : ℂ) * (starRingEnd ℂ) (z j) ^ m) =
        ((c i * c j : ℝ) : ℂ) * (z i ^ m * (starRingEnd ℂ) (z j) ^ m) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hsum : ∑ i, ∑ j, (u i * (starRingEnd ℂ) (u j)).re =
      Complex.normSq (∑ i, u i) := by
    have h := congrArg Complex.re (Complex.mul_conj (∑ i, u i))
    rw [Complex.ofReal_re] at h
    rw [← h, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [hterm]
  rw [hsum]
  exact Complex.normSq_nonneg _

/-- Induction step on the dimension: a kernel of `ℝ^(d+1)` that splits along the first coordinate as a
nonnegative combination of products `B(a) B(a') Z_m` of kernels `Z_m` that are positive semidefinite on `ℝ^d` is
positive semidefinite on `ℝ^(d+1)`. -/
theorem psd_step {d K : ℕ} (Z : ℝ → ℝ → ℝ → ℝ) (Zp : ℕ → ℝ → ℝ → ℝ → ℝ) (cf : ℕ → ℝ)
    (B : ℕ → ℝ → ℝ → ℝ) (hc : ∀ m, 0 ≤ cf m) (hp : ∀ m ∈ range (K + 1), PSD d (Zp m))
    (hid : ∀ a a' w P Q, Z (a * a' + w) (a * a + P) (a' * a' + Q) =
      ∑ m ∈ range (K + 1), cf m * B m a (a * a + P) * B m a' (a' * a' + Q) * Zp m w P Q) :
    PSD (d + 1) Z := by
  intro n y c
  set t : Fin n → Fin d → ℝ := fun i => Fin.tail (y i)
  set W : ℕ → Fin n → ℝ := fun m i => c i * B m (y i 0) (dot (y i) (y i))
  have key : ∀ i j, c i * c j * Z (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j)) =
      ∑ m ∈ range (K + 1), cf m * (W m i * W m j * Zp m (dot (t i) (t j)) (dot (t i) (t i)) (dot (t j) (t j))) := by
    intro i j
    have hi : dot (y i) (y i) = y i 0 * y i 0 + dot (t i) (t i) := dot_succ _ _
    have hj : dot (y j) (y j) = y j 0 * y j 0 + dot (t j) (t j) := dot_succ _ _
    have hij : dot (y i) (y j) = y i 0 * y j 0 + dot (t i) (t j) := dot_succ _ _
    simp only [W]
    rw [hij, hi, hj, hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hswap : ∀ F : ℕ → Fin n → Fin n → ℝ,
      ∑ i, ∑ j, ∑ m ∈ range (K + 1), F m i j = ∑ m ∈ range (K + 1), ∑ i, ∑ j, F m i j := by
    intro F
    calc ∑ i, ∑ j, ∑ m ∈ range (K + 1), F m i j = ∑ i, ∑ m ∈ range (K + 1), ∑ j, F m i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m ∈ range (K + 1), ∑ i, ∑ j, F m i j := Finset.sum_comm
  simp_rw [key]
  rw [hswap]
  refine Finset.sum_nonneg fun m hm => ?_
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (hc m) (hp m hm n t (W m))

end Kissing8

/- Source: lean/Kissing8/Addition3.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^3` to `ℝ^2`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^2`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 3 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA3 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (3 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^2` (Chebyshev, `Zc`). -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^3` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA3 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 2, 0 => 1/2
  | 2, 1 => 2/3
  | 2, 2 => 3/2
  | 3, 0 => 1/6
  | 3, 1 => 1/4
  | 3, 2 => 9/10
  | 3, 3 => 15/4
  | 4, 0 => 1/24
  | 4, 1 => 1/15
  | 4, 2 => 3/10
  | 4, 3 => 15/7
  | 4, 4 => 105/8
  | 5, 0 => 1/120
  | 5, 1 => 1/72
  | 5, 2 => 1/14
  | 5, 3 => 75/112
  | 5, 4 => 175/24
  | 5, 5 => 945/16
  | 6, 0 => 1/720
  | 6, 1 => 1/420
  | 6, 2 => 3/224
  | 6, 3 => 25/168
  | 6, 4 => 35/16
  | 6, 5 => 2835/88
  | 6, 6 => 10395/32
  | _, _ => 0

theorem cA3_nonneg (k m : ℕ) : 0 ≤ cA3 k m := by
  unfold cA3
  split <;> norm_num

theorem add3_0 (a a' w P Q : ℝ) :
    Zg 3 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA3 0 m * Zg (3 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_1 (a a' w P Q : ℝ) :
    Zg 3 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA3 1 m * Zg (3 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_2 (a a' w P Q : ℝ) :
    Zg 3 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA3 2 m * Zg (3 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_3 (a a' w P Q : ℝ) :
    Zg 3 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA3 3 m * Zg (3 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_4 (a a' w P Q : ℝ) :
    Zg 3 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA3 4 m * Zg (3 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_5 (a a' w P Q : ℝ) :
    Zg 3 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA3 5 m * Zg (3 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

theorem add3_6 (a a' w P Q : ℝ) :
    Zg 3 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA3 6 m * Zg (3 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (3 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zc m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA3, Zg, Zc]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Addition4.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^4` to `ℝ^3`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^3`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 4 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA4 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (4 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^3`. -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^4` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA4 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1/2
  | 1, 1 => 2
  | 2, 0 => 1/6
  | 2, 1 => 1
  | 2, 2 => 8/3
  | 3, 0 => 1/24
  | 3, 1 => 3/10
  | 3, 2 => 4/3
  | 3, 3 => 16/5
  | 4, 0 => 1/120
  | 4, 1 => 1/15
  | 4, 2 => 8/21
  | 4, 3 => 8/5
  | 4, 4 => 128/35
  | 5, 0 => 1/720
  | 5, 1 => 1/84
  | 5, 2 => 5/63
  | 5, 3 => 4/9
  | 5, 4 => 64/35
  | 5, 5 => 256/63
  | 6, 0 => 1/5040
  | 6, 1 => 1/560
  | 6, 2 => 5/378
  | 6, 3 => 4/45
  | 6, 4 => 192/385
  | 6, 5 => 128/63
  | 6, 6 => 1024/231
  | _, _ => 0

theorem cA4_nonneg (k m : ℕ) : 0 ≤ cA4 k m := by
  unfold cA4
  split <;> norm_num

theorem add4_0 (a a' w P Q : ℝ) :
    Zg 4 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA4 0 m * Zg (4 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_1 (a a' w P Q : ℝ) :
    Zg 4 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA4 1 m * Zg (4 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_2 (a a' w P Q : ℝ) :
    Zg 4 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA4 2 m * Zg (4 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_3 (a a' w P Q : ℝ) :
    Zg 4 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA4 3 m * Zg (4 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_4 (a a' w P Q : ℝ) :
    Zg 4 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA4 4 m * Zg (4 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_5 (a a' w P Q : ℝ) :
    Zg 4 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA4 5 m * Zg (4 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

theorem add4_6 (a a' w P Q : ℝ) :
    Zg 4 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA4 6 m * Zg (4 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (4 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zg 3 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA4, Zg]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Addition5.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^5` to `ℝ^4`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^4`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 5 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA5 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (5 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^4`. -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^5` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA5 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1/3
  | 1, 1 => 3/2
  | 2, 0 => 1/12
  | 2, 1 => 3/5
  | 2, 2 => 15/8
  | 3, 0 => 1/60
  | 3, 1 => 3/20
  | 3, 2 => 45/56
  | 3, 3 => 35/16
  | 4, 0 => 1/360
  | 4, 1 => 1/35
  | 4, 2 => 45/224
  | 4, 3 => 35/36
  | 4, 4 => 315/128
  | 5, 0 => 1/2520
  | 5, 1 => 1/224
  | 5, 2 => 25/672
  | 5, 3 => 35/144
  | 5, 4 => 1575/1408
  | 5, 5 => 693/256
  | 6, 0 => 1/20160
  | 6, 1 => 1/1680
  | 6, 2 => 5/896
  | 6, 3 => 35/792
  | 6, 4 => 1575/5632
  | 6, 5 => 2079/1664
  | 6, 6 => 3003/1024
  | _, _ => 0

theorem cA5_nonneg (k m : ℕ) : 0 ≤ cA5 k m := by
  unfold cA5
  split <;> norm_num

theorem add5_0 (a a' w P Q : ℝ) :
    Zg 5 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA5 0 m * Zg (5 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_1 (a a' w P Q : ℝ) :
    Zg 5 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA5 1 m * Zg (5 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_2 (a a' w P Q : ℝ) :
    Zg 5 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA5 2 m * Zg (5 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_3 (a a' w P Q : ℝ) :
    Zg 5 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA5 3 m * Zg (5 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_4 (a a' w P Q : ℝ) :
    Zg 5 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA5 4 m * Zg (5 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_5 (a a' w P Q : ℝ) :
    Zg 5 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA5 5 m * Zg (5 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

theorem add5_6 (a a' w P Q : ℝ) :
    Zg 5 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA5 6 m * Zg (5 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (5 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zg 4 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA5, Zg]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Addition6.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^6` to `ℝ^5`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^5`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 6 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA6 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (6 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^5`. -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^6` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA6 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1/4
  | 1, 1 => 4/3
  | 2, 0 => 1/20
  | 2, 1 => 4/9
  | 2, 2 => 8/5
  | 3, 0 => 1/120
  | 3, 1 => 2/21
  | 3, 2 => 3/5
  | 3, 3 => 64/35
  | 4, 0 => 1/840
  | 4, 1 => 1/63
  | 4, 2 => 2/15
  | 4, 3 => 128/175
  | 4, 4 => 128/63
  | 5, 0 => 1/6720
  | 5, 1 => 5/2268
  | 5, 2 => 1/45
  | 5, 3 => 64/385
  | 5, 4 => 160/189
  | 5, 5 => 512/231
  | 6, 0 => 1/60480
  | 6, 1 => 1/3780
  | 6, 2 => 1/330
  | 6, 3 => 32/1155
  | 6, 4 => 160/819
  | 6, 5 => 512/539
  | 6, 6 => 1024/429
  | _, _ => 0

theorem cA6_nonneg (k m : ℕ) : 0 ≤ cA6 k m := by
  unfold cA6
  split <;> norm_num

theorem add6_0 (a a' w P Q : ℝ) :
    Zg 6 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA6 0 m * Zg (6 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_1 (a a' w P Q : ℝ) :
    Zg 6 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA6 1 m * Zg (6 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_2 (a a' w P Q : ℝ) :
    Zg 6 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA6 2 m * Zg (6 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_3 (a a' w P Q : ℝ) :
    Zg 6 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA6 3 m * Zg (6 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_4 (a a' w P Q : ℝ) :
    Zg 6 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA6 4 m * Zg (6 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_5 (a a' w P Q : ℝ) :
    Zg 6 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA6 5 m * Zg (6 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

theorem add6_6 (a a' w P Q : ℝ) :
    Zg 6 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA6 6 m * Zg (6 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (6 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zg 5 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA6, Zg]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Addition7.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^7` to `ℝ^6`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^6`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 7 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA7 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (7 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^6`. -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^7` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA7 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1/5
  | 1, 1 => 5/4
  | 2, 0 => 1/30
  | 2, 1 => 5/14
  | 2, 2 => 35/24
  | 3, 0 => 1/210
  | 3, 1 => 15/224
  | 3, 2 => 35/72
  | 3, 3 => 105/64
  | 4, 0 => 1/1680
  | 4, 1 => 5/504
  | 4, 2 => 7/72
  | 4, 3 => 105/176
  | 4, 4 => 231/128
  | 5, 0 => 1/15120
  | 5, 1 => 5/4032
  | 5, 2 => 35/2376
  | 5, 3 => 175/1408
  | 5, 4 => 1155/1664
  | 5, 5 => 1001/512
  | 6, 0 => 1/151200
  | 6, 1 => 1/7392
  | 6, 2 => 35/19008
  | 6, 3 => 175/9152
  | 6, 4 => 495/3328
  | 6, 5 => 1001/1280
  | 6, 6 => 2145/1024
  | _, _ => 0

theorem cA7_nonneg (k m : ℕ) : 0 ≤ cA7 k m := by
  unfold cA7
  split <;> norm_num

theorem add7_0 (a a' w P Q : ℝ) :
    Zg 7 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA7 0 m * Zg (7 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_1 (a a' w P Q : ℝ) :
    Zg 7 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA7 1 m * Zg (7 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_2 (a a' w P Q : ℝ) :
    Zg 7 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA7 2 m * Zg (7 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_3 (a a' w P Q : ℝ) :
    Zg 7 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA7 3 m * Zg (7 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_4 (a a' w P Q : ℝ) :
    Zg 7 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA7 4 m * Zg (7 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_5 (a a' w P Q : ℝ) :
    Zg 7 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA7 5 m * Zg (7 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

theorem add7_6 (a a' w P Q : ℝ) :
    Zg 7 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA7 6 m * Zg (7 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (7 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zg 6 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA7, Zg]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Addition8.lean -/

/-! Solid Gegenbauer addition identities from `ℝ^8` to `ℝ^7`, degrees `k ≤ 6`.

Generated by `lean/gen/gen_addition8.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `x = (a, y)`, `x' = (a', y')` with `y, y' ∈ ℝ^7`, `w = ⟪y, y'⟫`, `P = ‖y‖²`, `Q = ‖y'‖²`:
`Zg 8 k ⟪x, x'⟫ ‖x‖² ‖x'‖² = ∑_{m ≤ k} cA8 k m · B(a) · B(a') · Z_m(w, P, Q)` with
`B(a) = Zg (8 + 2m) (k - m) a ‖x‖² 1` and `Z_m` the kernel of `ℝ^7`. -/

namespace Kissing8

/-- The coefficients of the identities from `ℝ^8` (`0` outside `m ≤ k ≤ 6`). -/
noncomputable def cA8 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1/6
  | 1, 1 => 6/5
  | 2, 0 => 1/42
  | 2, 1 => 3/10
  | 2, 2 => 48/35
  | 3, 0 => 1/336
  | 3, 1 => 1/20
  | 3, 2 => 72/175
  | 3, 3 => 32/21
  | 4, 0 => 1/3024
  | 4, 1 => 1/150
  | 4, 2 => 144/1925
  | 4, 3 => 32/63
  | 4, 4 => 128/77
  | 5, 0 => 1/30240
  | 5, 1 => 1/1320
  | 5, 2 => 4/385
  | 5, 3 => 80/819
  | 5, 4 => 320/539
  | 5, 5 => 256/143
  | 6, 0 => 1/332640
  | 6, 1 => 1/13200
  | 6, 2 => 6/5005
  | 6, 3 => 80/5733
  | 6, 4 => 64/539
  | 6, 5 => 96/143
  | 6, 6 => 4096/2145
  | _, _ => 0

theorem cA8_nonneg (k m : ℕ) : 0 ≤ cA8 k m := by
  unfold cA8
  split <;> norm_num

theorem add8_0 (a a' w P Q : ℝ) :
    Zg 8 0 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 1,
      cA8 0 m * Zg (8 + 2 * m) (0 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (0 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_1 (a a' w P Q : ℝ) :
    Zg 8 1 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 2,
      cA8 1 m * Zg (8 + 2 * m) (1 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (1 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_2 (a a' w P Q : ℝ) :
    Zg 8 2 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 3,
      cA8 2 m * Zg (8 + 2 * m) (2 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (2 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_3 (a a' w P Q : ℝ) :
    Zg 8 3 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 4,
      cA8 3 m * Zg (8 + 2 * m) (3 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (3 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_4 (a a' w P Q : ℝ) :
    Zg 8 4 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 5,
      cA8 4 m * Zg (8 + 2 * m) (4 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (4 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_5 (a a' w P Q : ℝ) :
    Zg 8 5 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 6,
      cA8 5 m * Zg (8 + 2 * m) (5 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (5 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

theorem add8_6 (a a' w P Q : ℝ) :
    Zg 8 6 (a * a' + w) (a * a + P) (a' * a' + Q) = ∑ m ∈ Finset.range 7,
      cA8 6 m * Zg (8 + 2 * m) (6 - m) a (a * a + P) 1 * Zg (8 + 2 * m) (6 - m) a' (a' * a' + Q) 1
        * Zg 7 m w P Q := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  simp only [cA8, Zg]
  push_cast
  ring

end Kissing8

/- Source: lean/Kissing8/Positivity.lean -/

/-!
# Positive semidefiniteness of the Gegenbauer kernels of `ℝ⁸`, degrees `k ≤ 6`

Induction on the dimension: `psd_Zc` on `ℝ²`, then `psd_step` with the generated identities `add3_k`, …,
`add8_k` (`Kissing8.Addition3` … `Kissing8.Addition8`) gives `PSD d (Zg d k)` for `d = 3, …, 8` and `k ≤ 6`.
Each case is one application of `psd_step`; the coefficients are nonnegative by `cA{d}_nonneg`.
-/

namespace Kissing8

open Finset

theorem psd3 (k : ℕ) (hk : k ≤ 6) : PSD 3 (Zg 3 k) := by
  interval_cases k
  · exact psd_step (d := 2) (K := 0) (Zg 3 0) Zc (cA3 0)
      (fun m a r => Zg (3 + 2 * m) (0 - m) a r 1) (cA3_nonneg 0) (fun m _ => psd_Zc m) (add3_0)
  · exact psd_step (d := 2) (K := 1) (Zg 3 1) Zc (cA3 1)
      (fun m a r => Zg (3 + 2 * m) (1 - m) a r 1) (cA3_nonneg 1) (fun m _ => psd_Zc m) (add3_1)
  · exact psd_step (d := 2) (K := 2) (Zg 3 2) Zc (cA3 2)
      (fun m a r => Zg (3 + 2 * m) (2 - m) a r 1) (cA3_nonneg 2) (fun m _ => psd_Zc m) (add3_2)
  · exact psd_step (d := 2) (K := 3) (Zg 3 3) Zc (cA3 3)
      (fun m a r => Zg (3 + 2 * m) (3 - m) a r 1) (cA3_nonneg 3) (fun m _ => psd_Zc m) (add3_3)
  · exact psd_step (d := 2) (K := 4) (Zg 3 4) Zc (cA3 4)
      (fun m a r => Zg (3 + 2 * m) (4 - m) a r 1) (cA3_nonneg 4) (fun m _ => psd_Zc m) (add3_4)
  · exact psd_step (d := 2) (K := 5) (Zg 3 5) Zc (cA3 5)
      (fun m a r => Zg (3 + 2 * m) (5 - m) a r 1) (cA3_nonneg 5) (fun m _ => psd_Zc m) (add3_5)
  · exact psd_step (d := 2) (K := 6) (Zg 3 6) Zc (cA3 6)
      (fun m a r => Zg (3 + 2 * m) (6 - m) a r 1) (cA3_nonneg 6) (fun m _ => psd_Zc m) (add3_6)

theorem psd4 (k : ℕ) (hk : k ≤ 6) : PSD 4 (Zg 4 k) := by
  interval_cases k
  · exact psd_step (d := 3) (K := 0) (Zg 4 0) (Zg 3) (cA4 0)
      (fun m a r => Zg (4 + 2 * m) (0 - m) a r 1) (cA4_nonneg 0) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_0)
  · exact psd_step (d := 3) (K := 1) (Zg 4 1) (Zg 3) (cA4 1)
      (fun m a r => Zg (4 + 2 * m) (1 - m) a r 1) (cA4_nonneg 1) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_1)
  · exact psd_step (d := 3) (K := 2) (Zg 4 2) (Zg 3) (cA4 2)
      (fun m a r => Zg (4 + 2 * m) (2 - m) a r 1) (cA4_nonneg 2) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_2)
  · exact psd_step (d := 3) (K := 3) (Zg 4 3) (Zg 3) (cA4 3)
      (fun m a r => Zg (4 + 2 * m) (3 - m) a r 1) (cA4_nonneg 3) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_3)
  · exact psd_step (d := 3) (K := 4) (Zg 4 4) (Zg 3) (cA4 4)
      (fun m a r => Zg (4 + 2 * m) (4 - m) a r 1) (cA4_nonneg 4) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_4)
  · exact psd_step (d := 3) (K := 5) (Zg 4 5) (Zg 3) (cA4 5)
      (fun m a r => Zg (4 + 2 * m) (5 - m) a r 1) (cA4_nonneg 5) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_5)
  · exact psd_step (d := 3) (K := 6) (Zg 4 6) (Zg 3) (cA4 6)
      (fun m a r => Zg (4 + 2 * m) (6 - m) a r 1) (cA4_nonneg 6) (fun m hm => psd3 m (by rw [Finset.mem_range] at hm; omega)) (add4_6)

theorem psd5 (k : ℕ) (hk : k ≤ 6) : PSD 5 (Zg 5 k) := by
  interval_cases k
  · exact psd_step (d := 4) (K := 0) (Zg 5 0) (Zg 4) (cA5 0)
      (fun m a r => Zg (5 + 2 * m) (0 - m) a r 1) (cA5_nonneg 0) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_0)
  · exact psd_step (d := 4) (K := 1) (Zg 5 1) (Zg 4) (cA5 1)
      (fun m a r => Zg (5 + 2 * m) (1 - m) a r 1) (cA5_nonneg 1) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_1)
  · exact psd_step (d := 4) (K := 2) (Zg 5 2) (Zg 4) (cA5 2)
      (fun m a r => Zg (5 + 2 * m) (2 - m) a r 1) (cA5_nonneg 2) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_2)
  · exact psd_step (d := 4) (K := 3) (Zg 5 3) (Zg 4) (cA5 3)
      (fun m a r => Zg (5 + 2 * m) (3 - m) a r 1) (cA5_nonneg 3) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_3)
  · exact psd_step (d := 4) (K := 4) (Zg 5 4) (Zg 4) (cA5 4)
      (fun m a r => Zg (5 + 2 * m) (4 - m) a r 1) (cA5_nonneg 4) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_4)
  · exact psd_step (d := 4) (K := 5) (Zg 5 5) (Zg 4) (cA5 5)
      (fun m a r => Zg (5 + 2 * m) (5 - m) a r 1) (cA5_nonneg 5) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_5)
  · exact psd_step (d := 4) (K := 6) (Zg 5 6) (Zg 4) (cA5 6)
      (fun m a r => Zg (5 + 2 * m) (6 - m) a r 1) (cA5_nonneg 6) (fun m hm => psd4 m (by rw [Finset.mem_range] at hm; omega)) (add5_6)

theorem psd6 (k : ℕ) (hk : k ≤ 6) : PSD 6 (Zg 6 k) := by
  interval_cases k
  · exact psd_step (d := 5) (K := 0) (Zg 6 0) (Zg 5) (cA6 0)
      (fun m a r => Zg (6 + 2 * m) (0 - m) a r 1) (cA6_nonneg 0) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_0)
  · exact psd_step (d := 5) (K := 1) (Zg 6 1) (Zg 5) (cA6 1)
      (fun m a r => Zg (6 + 2 * m) (1 - m) a r 1) (cA6_nonneg 1) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_1)
  · exact psd_step (d := 5) (K := 2) (Zg 6 2) (Zg 5) (cA6 2)
      (fun m a r => Zg (6 + 2 * m) (2 - m) a r 1) (cA6_nonneg 2) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_2)
  · exact psd_step (d := 5) (K := 3) (Zg 6 3) (Zg 5) (cA6 3)
      (fun m a r => Zg (6 + 2 * m) (3 - m) a r 1) (cA6_nonneg 3) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_3)
  · exact psd_step (d := 5) (K := 4) (Zg 6 4) (Zg 5) (cA6 4)
      (fun m a r => Zg (6 + 2 * m) (4 - m) a r 1) (cA6_nonneg 4) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_4)
  · exact psd_step (d := 5) (K := 5) (Zg 6 5) (Zg 5) (cA6 5)
      (fun m a r => Zg (6 + 2 * m) (5 - m) a r 1) (cA6_nonneg 5) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_5)
  · exact psd_step (d := 5) (K := 6) (Zg 6 6) (Zg 5) (cA6 6)
      (fun m a r => Zg (6 + 2 * m) (6 - m) a r 1) (cA6_nonneg 6) (fun m hm => psd5 m (by rw [Finset.mem_range] at hm; omega)) (add6_6)

theorem psd7 (k : ℕ) (hk : k ≤ 6) : PSD 7 (Zg 7 k) := by
  interval_cases k
  · exact psd_step (d := 6) (K := 0) (Zg 7 0) (Zg 6) (cA7 0)
      (fun m a r => Zg (7 + 2 * m) (0 - m) a r 1) (cA7_nonneg 0) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_0)
  · exact psd_step (d := 6) (K := 1) (Zg 7 1) (Zg 6) (cA7 1)
      (fun m a r => Zg (7 + 2 * m) (1 - m) a r 1) (cA7_nonneg 1) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_1)
  · exact psd_step (d := 6) (K := 2) (Zg 7 2) (Zg 6) (cA7 2)
      (fun m a r => Zg (7 + 2 * m) (2 - m) a r 1) (cA7_nonneg 2) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_2)
  · exact psd_step (d := 6) (K := 3) (Zg 7 3) (Zg 6) (cA7 3)
      (fun m a r => Zg (7 + 2 * m) (3 - m) a r 1) (cA7_nonneg 3) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_3)
  · exact psd_step (d := 6) (K := 4) (Zg 7 4) (Zg 6) (cA7 4)
      (fun m a r => Zg (7 + 2 * m) (4 - m) a r 1) (cA7_nonneg 4) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_4)
  · exact psd_step (d := 6) (K := 5) (Zg 7 5) (Zg 6) (cA7 5)
      (fun m a r => Zg (7 + 2 * m) (5 - m) a r 1) (cA7_nonneg 5) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_5)
  · exact psd_step (d := 6) (K := 6) (Zg 7 6) (Zg 6) (cA7 6)
      (fun m a r => Zg (7 + 2 * m) (6 - m) a r 1) (cA7_nonneg 6) (fun m hm => psd6 m (by rw [Finset.mem_range] at hm; omega)) (add7_6)

theorem psd8 (k : ℕ) (hk : k ≤ 6) : PSD 8 (Zg 8 k) := by
  interval_cases k
  · exact psd_step (d := 7) (K := 0) (Zg 8 0) (Zg 7) (cA8 0)
      (fun m a r => Zg (8 + 2 * m) (0 - m) a r 1) (cA8_nonneg 0) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_0)
  · exact psd_step (d := 7) (K := 1) (Zg 8 1) (Zg 7) (cA8 1)
      (fun m a r => Zg (8 + 2 * m) (1 - m) a r 1) (cA8_nonneg 1) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_1)
  · exact psd_step (d := 7) (K := 2) (Zg 8 2) (Zg 7) (cA8 2)
      (fun m a r => Zg (8 + 2 * m) (2 - m) a r 1) (cA8_nonneg 2) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_2)
  · exact psd_step (d := 7) (K := 3) (Zg 8 3) (Zg 7) (cA8 3)
      (fun m a r => Zg (8 + 2 * m) (3 - m) a r 1) (cA8_nonneg 3) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_3)
  · exact psd_step (d := 7) (K := 4) (Zg 8 4) (Zg 7) (cA8 4)
      (fun m a r => Zg (8 + 2 * m) (4 - m) a r 1) (cA8_nonneg 4) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_4)
  · exact psd_step (d := 7) (K := 5) (Zg 8 5) (Zg 7) (cA8 5)
      (fun m a r => Zg (8 + 2 * m) (5 - m) a r 1) (cA8_nonneg 5) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_5)
  · exact psd_step (d := 7) (K := 6) (Zg 8 6) (Zg 7) (cA8 6)
      (fun m a r => Zg (8 + 2 * m) (6 - m) a r 1) (cA8_nonneg 6) (fun m hm => psd7 m (by rw [Finset.mem_range] at hm; omega)) (add8_6)

end Kissing8

/- Source: lean/Kissing8/Delsarte.lean -/

/-!
# The two-point (Delsarte) bound in `ℝ⁸`: at most 240 unit vectors with inner products `≤ 1/2`

The polynomial `fL t = (t + 1) (t + 1/2)² t² (t - 1/2)` of Levenshtein and of Odlyzko and Sloane (1979)

* is `≤ 0` on `[-1, 1/2]` (`fL_nonpos`: a product of nonnegative factors and `t - 1/2 ≤ 0`);
* is a nonnegative combination `∑_{k ≤ 6} alpha k · Zg 8 k t 1 1` of the Gegenbauer polynomials of `S⁷`
  (`fL_eq`), with `alpha 0 = 3/320`;
* has `fL 1 = 9/4`.

For unit vectors `x₁, …, x_N` of `ℝ⁸` with `⟪xᵢ, xⱼ⟫ ≤ 1/2` (`i ≠ j`), the sum `S = ∑ i j, fL ⟪xᵢ, xⱼ⟫` is at most
`N · 9/4` (only the diagonal terms can be positive) and at least `3/320 · N²` (the `k = 0` term; the others are
`≥ 0` by positive semidefiniteness, `psd8`). Hence `N ≤ (9/4) / (3/320) = 240` (`card_le_240`).
-/

namespace Kissing8

open Finset
open scoped RealInnerProductSpace

/-- The polynomial of the two-point bound. -/
noncomputable def fL (t : ℝ) : ℝ := (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2)

/-- Its coefficients in the `k!`-scaled Gegenbauer polynomials `Zg 8 k t 1 1` of `S⁷`. -/
noncomputable def alpha : ℕ → ℝ
  | 0 => 3 / 320
  | 1 => 1 / 80
  | 2 => 5 / 896
  | 3 => 13 / 8960
  | 4 => 19 / 92160
  | 5 => 1 / 53760
  | 6 => 1 / 1290240
  | _ => 0

theorem alpha_nonneg (k : ℕ) : 0 ≤ alpha k := by
  unfold alpha
  split <;> norm_num

theorem fL_eq (t : ℝ) : fL t = ∑ k ∈ range 7, alpha k * Zg 8 k t 1 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, alpha, Zg, fL]
  push_cast
  ring

theorem fL_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1 / 2) : fL t ≤ 0 := by
  unfold fL
  have h : 0 ≤ (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)

theorem fL_one : fL 1 = 9 / 4 := by
  unfold fL
  norm_num

/-- Positive semidefiniteness for unit vectors of `ℝ⁸`, with all weights `1`. -/
theorem psd8_unit (k : ℕ) (hk : k ≤ 6) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 8))
    (hx : ∀ i, ‖x i‖ = 1) : 0 ≤ ∑ i, ∑ j, Zg 8 k ⟪x i, x j⟫ 1 1 := by
  have h := psd8 k hk N (fun i l => x i l) (fun _ => 1)
  have hd : ∀ i j, dot (fun l => x i l) (fun l => x j l) = ⟪x i, x j⟫ := by
    intro i j
    simp [dot, PiLp.inner_apply, mul_comm]
  have h1 : ∀ i, ⟪x i, x i⟫ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hx i]
    norm_num
  simpa [hd, h1, hx] using h

/-- **The two-point bound.** At most 240 unit vectors of `ℝ⁸` have pairwise inner products `≤ 1/2`. -/
theorem card_le_240 {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 8)) (hx : ∀ i, ‖x i‖ = 1)
    (hxy : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1 / 2) : N ≤ 240 := by
  have h1 : ∀ i, ⟪x i, x i⟫ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hx i]
    norm_num
  have hlow1 : ∀ i j, -1 ≤ ⟪x i, x j⟫ := by
    intro i j
    have h := abs_real_inner_le_norm (x i) (x j)
    rw [hx i, hx j] at h
    linarith [neg_abs_le ⟪x i, x j⟫]
  set S := ∑ i, ∑ j, fL ⟪x i, x j⟫ with hS
  -- `S ≤ N · 9/4`: only the diagonal terms can be positive
  have hup : S ≤ N * (9 / 4) := by
    have hrow : ∀ i, ∑ j, fL ⟪x i, x j⟫ ≤ 9 / 4 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (mem_univ i), h1 i, fL_one]
      have hrest : ∑ j ∈ univ.erase i, fL ⟪x i, x j⟫ ≤ 0 :=
        sum_nonpos fun j hj => fL_nonpos (hlow1 i j) (hxy i j (ne_of_mem_erase hj).symm)
      linarith
    calc S ≤ ∑ _i : Fin N, (9 / 4 : ℝ) := sum_le_sum fun i _ => hrow i
      _ = N * (9 / 4) := by simp
  -- `S ≥ 3/320 · N²`: the constant term, plus nonnegative terms
  have hswap : ∀ F : ℕ → Fin N → Fin N → ℝ,
      ∑ i, ∑ j, ∑ k ∈ range 7, F k i j = ∑ k ∈ range 7, ∑ i, ∑ j, F k i j := by
    intro F
    calc ∑ i, ∑ j, ∑ k ∈ range 7, F k i j = ∑ i, ∑ k ∈ range 7, ∑ j, F k i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ range 7, ∑ i, ∑ j, F k i j := Finset.sum_comm
  have hexp : S = ∑ k ∈ range 7, alpha k * ∑ i, ∑ j, Zg 8 k ⟪x i, x j⟫ 1 1 := by
    simp_rw [hS, fL_eq, Finset.mul_sum]
    exact hswap _
  have hlow : 3 / 320 * (N : ℝ) ^ 2 ≤ S := by
    rw [hexp, Finset.sum_range_succ']
    have h0 : alpha 0 * ∑ i : Fin N, ∑ j : Fin N, Zg 8 0 ⟪x i, x j⟫ 1 1 = 3 / 320 * (N : ℝ) ^ 2 := by
      simp [alpha, Zg]
      ring
    have hrest : 0 ≤ ∑ k ∈ range 6, alpha (k + 1) * ∑ i, ∑ j, Zg 8 (k + 1) ⟪x i, x j⟫ 1 1 :=
      sum_nonneg fun k hk => mul_nonneg (alpha_nonneg _)
        (psd8_unit (k + 1) (by rw [Finset.mem_range] at hk; omega) x hx)
    linarith
  have hN : (N : ℝ) ≤ 240 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have hpos : (0 : ℝ) < N := by exact_mod_cast h
      nlinarith
  exact_mod_cast hN

end Kissing8

open scoped InnerProductSpace

namespace KissingNumber

/-- A bound on the size of indexed unit spherical codes bounds the kissing number. -/
theorem kissing_number_eight_upper_of_indexed_bound
    (bound : ∀ {N : ℕ} (x : Fin N → Ambient 8), (∀ i, ‖x i‖ = 1) →
      (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ (1 : ℝ) / 2) → N ≤ 240) :
    kissingNumber 8 ≤ (240 : ℕ∞) := by
  unfold kissingNumber
  refine iSup_le fun C => ?_
  classical
  let e : Fin C.points.card ≃ C.points := C.points.equivFin.symm
  let x : Fin C.points.card → Ambient 8 := fun i => (e i).val
  have hUnit (i : Fin C.points.card) : ‖x i‖ = 1 :=
    C.unit_norm (x i) (e i).property
  have hSep (i j : Fin C.points.card) (hij : i ≠ j) :
      ⟪x i, x j⟫_ℝ ≤ (1 : ℝ) / 2 :=
    C.inner_le (x i) (e i).property (x j) (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))
  exact_mod_cast (bound x hUnit hSep)

end KissingNumber

theorem solution : KissingNumber.kissingNumber 8 = (240 : ℕ∞) :=
  le_antisymm
    (KissingNumber.kissing_number_eight_upper_of_indexed_bound @Kissing8.card_le_240)
    LefebvreVariations.kissing_number_eight_lower

#print axioms solution

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
