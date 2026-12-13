-- Prove2me | solution 1 for MagicSquares.TypeP.LorchM_delta_certificate_v3
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:52:39.956584+00:00
-- url     : https://prove2.me/submissions/2d612f14-6c2a-4833-952a-5bbff844f74a

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-!
# Lorch §4, equation (3): the δ-certificate for the *repaired* matrix

This file is TARGET A of the continuation run.  It ports, without changing the
argument, the general proof checked in `.ultramath/smxlwuqwm/m6/Sol_fixed_certificate.lean`
to the current definitions module `Definitions.Def_LorchLinear_v3`.

`Definitions/Def_LorchLinear` transcribes the correction columns of Lorch,
*Linear Type-p Most-Perfect Squares* (arXiv:1712.09600), §4, with both the
summation range and the sign shifted by one.  The paper (one-based columns) has

* `m_r    = ℓ̃_r    + Σ_{j=2}^{r-1} (-1)^(j+1) ℓ̃_{r-j}`
* `m_{2r} = ℓ̃_{2r} + Σ_{j=2}^{r-1} (-1)^(j+1) ℓ̃_{2r-j}`

i.e. in zero-based columns `k ≤ r-3` with sign `(-1)^(r-k)`, and `r ≤ k ≤ 2r-3`
with sign `(-1)^(2r-k)`.  The original platform file `Def_LorchLinear` had
`1 ≤ k ≤ r-2` with sign `(-1)^(r-k+1)`, and `r+1 ≤ k ≤ 2r-2` with sign
`(-1)^(2r-k+1)`.  `Def_LorchLinear_v2`/`_v3` repair exactly those two sums, via
the *equivalent* formulations `k.val + 3 ≤ r` and `r ≤ k.val ∧ k.val + 3 ≤ 2*r`
(empty for `r = 2`, so no truncated subtraction is involved); every other
definition is untouched.

The whole content is the four-column computation `four_columns`: columns
`r-2, r-1, 2r-2, 2r-1` of `L̃` with signs `-,+,-,+` sum to `e_1 + e_{r+1}`, and
the coefficient identity `delta_coeff` shows that `δ` together with the two
correction columns reproduces exactly those four coefficients.  Hence
`M · δ = e_1 + e_{r+1}` for every prime `p` and every `r ≥ 2`, and `δ` is
nowhere zero.

The two `example`s at the end check that `LorchM` is literally the matrix
printed in Lorch's equations (1) and (2), i.e. the repaired definition is not
some other matrix that happens to satisfy the certificate.
-/

namespace MagicSquares
namespace TypeP

open Finset

variable {p r : ℕ} [Fact p.Prime]

/-! ## Sign bookkeeping -/

lemma neg_one_pow_two_mul (n : ℕ) : (-1 : ZMod p) ^ (2 * n) = 1 := by
  rw [pow_mul]; norm_num

lemma neg_one_pow_two_mul_add_one (n : ℕ) : (-1 : ZMod p) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul, one_mul]

/-! ## The vector `δ` -/

lemma delta_of_lt (k : Fin (2 * r)) (hk : k.val < r) :
    delta (p := p) r k = (-1 : ZMod p) ^ (r + k.val + 1) := by
  simp [delta, hk]

lemma delta_of_ge (k : Fin (2 * r)) (hk : r ≤ k.val) :
    delta (p := p) r k = (-1 : ZMod p) ^ (k.val + 1) := by
  have h : r + (k.val - r) + 1 = k.val + 1 := by omega
  simp only [delta, Nat.not_lt.mpr hk, if_false, h]

lemma delta_left_special (hr : 2 ≤ r) :
    delta (p := p) r ⟨r - 1, by omega⟩ = 1 := by
  have hk : (⟨r - 1, by omega⟩ : Fin (2 * r)).val = r - 1 := rfl
  rw [delta_of_lt _ (by rw [hk]; omega), hk, show r + (r - 1) + 1 = 2 * r by omega]
  exact neg_one_pow_two_mul r

lemma delta_right_special (hr : 2 ≤ r) :
    delta (p := p) r ⟨2 * r - 1, by omega⟩ = 1 := by
  have hk : (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val = 2 * r - 1 := rfl
  rw [delta_of_ge _ (by rw [hk]; omega), hk, show 2 * r - 1 + 1 = 2 * r by omega]
  exact neg_one_pow_two_mul r

lemma delta_ne_zero (k : Fin (2 * r)) : delta (p := p) r k ≠ 0 := by
  rw [delta]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-! ## The four special columns of `L̃` -/

lemma Ltilde_col_a (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (Ltilde r i ⟨r - 2, by omega⟩ : ℤ) =
      (if r < i.val then 1 else 0) - (if i.val = 0 ∨ i.val = r then 1 else 0) := by
  rw [Ltilde, Lfull]
  by_cases h : r < i.val
  · rw [if_pos h,
      if_pos (by omega : (i.val < r ∧ r ≤ r - 2 ∧ i.val + (r - 2 - r) + 2 > r) ∨
        (r ≤ i.val ∧ r - 2 < r ∧ (i.val - r) + (r - 2) + 2 > r))]
    ring
  · rw [if_neg h,
      if_neg (by omega : ¬((i.val < r ∧ r ≤ r - 2 ∧ i.val + (r - 2 - r) + 2 > r) ∨
        (r ≤ i.val ∧ r - 2 < r ∧ (i.val - r) + (r - 2) + 2 > r)))]
    ring

lemma Ltilde_col_b (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (Ltilde r i ⟨r - 1, by omega⟩ : ℤ) =
      (if r ≤ i.val then 1 else 0) - (if i.val = 0 ∨ i.val = r then 1 else 0) := by
  rw [Ltilde, Lfull]
  by_cases h : r ≤ i.val
  · rw [if_pos h,
      if_pos (by omega : (i.val < r ∧ r ≤ r - 1 ∧ i.val + (r - 1 - r) + 2 > r) ∨
        (r ≤ i.val ∧ r - 1 < r ∧ (i.val - r) + (r - 1) + 2 > r))]
    ring
  · rw [if_neg h,
      if_neg (by omega : ¬((i.val < r ∧ r ≤ r - 1 ∧ i.val + (r - 1 - r) + 2 > r) ∨
        (r ≤ i.val ∧ r - 1 < r ∧ (i.val - r) + (r - 1) + 2 > r)))]
    ring

lemma Ltilde_col_c (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (Ltilde r i ⟨2 * r - 2, by omega⟩ : ℤ) =
      (if i.val < r ∧ 0 < i.val then 1 else 0) -
        (if i.val = 0 ∨ i.val = r then 1 else 0) := by
  rw [Ltilde, Lfull]
  by_cases h : i.val < r ∧ 0 < i.val
  · rw [if_pos h,
      if_pos (by omega : (i.val < r ∧ r ≤ 2 * r - 2 ∧ i.val + (2 * r - 2 - r) + 2 > r) ∨
        (r ≤ i.val ∧ 2 * r - 2 < r ∧ (i.val - r) + (2 * r - 2) + 2 > r))]
    ring
  · rw [if_neg h,
      if_neg (by omega : ¬((i.val < r ∧ r ≤ 2 * r - 2 ∧ i.val + (2 * r - 2 - r) + 2 > r) ∨
        (r ≤ i.val ∧ 2 * r - 2 < r ∧ (i.val - r) + (2 * r - 2) + 2 > r)))]
    ring

lemma Ltilde_col_d (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (Ltilde r i ⟨2 * r - 1, by omega⟩ : ℤ) =
      (if i.val < r then 1 else 0) - (if i.val = 0 ∨ i.val = r then 1 else 0) := by
  rw [Ltilde, Lfull]
  by_cases h : i.val < r
  · rw [if_pos h,
      if_pos (by omega : (i.val < r ∧ r ≤ 2 * r - 1 ∧ i.val + (2 * r - 1 - r) + 2 > r) ∨
        (r ≤ i.val ∧ 2 * r - 1 < r ∧ (i.val - r) + (2 * r - 1) + 2 > r))]
    ring
  · rw [if_neg h,
      if_neg (by omega : ¬((i.val < r ∧ r ≤ 2 * r - 1 ∧ i.val + (2 * r - 1 - r) + 2 > r) ∨
        (r ≤ i.val ∧ 2 * r - 1 < r ∧ (i.val - r) + (2 * r - 1) + 2 > r)))]
    ring

/-- The four columns `r-2`, `r-1`, `2r-2`, `2r-1` of `L̃`, with signs `-,+,-,+`,
add up to `e_1 + e_{r+1}`. -/
lemma four_columns (hr : 2 ≤ r) (i : Fin (2 * r)) :
    -((Ltilde r i ⟨r - 2, by omega⟩ : ℤ)) + (Ltilde r i ⟨r - 1, by omega⟩ : ℤ) -
        (Ltilde r i ⟨2 * r - 2, by omega⟩ : ℤ) + (Ltilde r i ⟨2 * r - 1, by omega⟩ : ℤ) =
      ((if i.val = 0 then 1 else 0) + (if i.val = r then 1 else 0) : ℤ) := by
  rw [Ltilde_col_a hr i, Ltilde_col_b hr i, Ltilde_col_c hr i, Ltilde_col_d hr i]
  rcases Nat.lt_trichotomy i.val r with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos i.val with hz | hpos
    · rw [if_neg (by omega : ¬ r < i.val), if_neg (by omega : ¬ r ≤ i.val),
        if_neg (by omega : ¬ (i.val < r ∧ 0 < i.val)),
        if_pos (by omega : i.val < r),
        if_pos (by omega : i.val = 0 ∨ i.val = r),
        if_pos hz, if_neg (by omega : ¬ i.val = r)]
      norm_num
    · rw [if_neg (by omega : ¬ r < i.val), if_neg (by omega : ¬ r ≤ i.val),
        if_pos (by omega : i.val < r ∧ 0 < i.val),
        if_pos (by omega : i.val < r),
        if_neg (by omega : ¬ (i.val = 0 ∨ i.val = r)),
        if_neg (by omega : ¬ i.val = 0), if_neg (by omega : ¬ i.val = r)]
      norm_num
  · rw [if_neg (by omega : ¬ r < i.val), if_pos (by omega : r ≤ i.val),
      if_neg (by omega : ¬ (i.val < r ∧ 0 < i.val)),
      if_neg (by omega : ¬ i.val < r),
      if_pos (by omega : i.val = 0 ∨ i.val = r),
      if_neg (by omega : ¬ i.val = 0), if_pos heq]
    norm_num
  · rw [if_pos (by omega : r < i.val), if_pos (by omega : r ≤ i.val),
      if_neg (by omega : ¬ (i.val < r ∧ 0 < i.val)),
      if_neg (by omega : ¬ i.val < r),
      if_neg (by omega : ¬ (i.val = 0 ∨ i.val = r)),
      if_neg (by omega : ¬ i.val = 0), if_neg (by omega : ¬ i.val = r)]
    norm_num

/-! ## The coefficient identity -/

/-- The coefficient of the `k`-th column of `L̃` in `M · δ`: `δ` plus the two
correction columns.  It is `-1` at `k = r-2`, `+1` at `k = r-1`, `-1` at
`k = 2r-2`, `+1` at `k = 2r-1`, and `0` elsewhere. -/
lemma delta_coeff (hr : 2 ≤ r) (k : Fin (2 * r)) :
    delta (p := p) r k +
        (if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0) +
        (if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then (-1 : ZMod p) ^ (2 * r - k.val) else 0) =
      (if k.val = r - 2 then (-1 : ZMod p) else 0) + (if k.val = r - 1 then 1 else 0) +
        (if k.val = 2 * r - 2 then (-1 : ZMod p) else 0) +
        (if k.val = 2 * r - 1 then 1 else 0) := by
  rcases Nat.lt_or_ge k.val r with hlt | hge
  · rw [delta_of_lt k hlt, if_neg (by omega : ¬ (r ≤ k.val ∧ k.val + 3 ≤ 2 * r))]
    by_cases h3 : k.val + 3 ≤ r
    · rw [if_pos h3, if_neg (by omega : ¬ k.val = r - 2), if_neg (by omega : ¬ k.val = r - 1),
        if_neg (by omega : ¬ k.val = 2 * r - 2), if_neg (by omega : ¬ k.val = 2 * r - 1)]
      have h1 : r + k.val + 1 = (r - k.val) + (2 * k.val + 1) := by omega
      rw [h1, pow_add, neg_one_pow_two_mul_add_one]
      ring
    · rw [if_neg h3]
      rcases (by omega : k.val = r - 2 ∨ k.val = r - 1) with h | h
      · rw [h, if_pos rfl, if_neg (by omega : ¬ r - 2 = r - 1),
          if_neg (by omega : ¬ r - 2 = 2 * r - 2), if_neg (by omega : ¬ r - 2 = 2 * r - 1)]
        rw [show r + (r - 2) + 1 = 2 * (r - 1) + 1 by omega, neg_one_pow_two_mul_add_one]
        ring
      · rw [h, if_neg (by omega : ¬ r - 1 = r - 2), if_pos rfl,
          if_neg (by omega : ¬ r - 1 = 2 * r - 2), if_neg (by omega : ¬ r - 1 = 2 * r - 1)]
        rw [show r + (r - 1) + 1 = 2 * r by omega, neg_one_pow_two_mul]
        ring
  · rw [delta_of_ge k hge, if_neg (by omega : ¬ k.val + 3 ≤ r)]
    by_cases h3 : k.val + 3 ≤ 2 * r
    · rw [if_pos ⟨hge, h3⟩, if_neg (by omega : ¬ k.val = r - 2),
        if_neg (by omega : ¬ k.val = r - 1), if_neg (by omega : ¬ k.val = 2 * r - 2),
        if_neg (by omega : ¬ k.val = 2 * r - 1)]
      have h2 : (-1 : ZMod p) ^ (2 * r - k.val) = (-1 : ZMod p) ^ k.val := by
        have h3' : 2 * r - k.val + 2 * (k.val - r) = k.val := by omega
        have hpp := pow_add (-1 : ZMod p) (2 * r - k.val) (2 * (k.val - r))
        rw [h3', neg_one_pow_two_mul, mul_one] at hpp
        exact hpp.symm
      rw [h2, pow_succ]
      ring
    · rw [if_neg (fun hc => h3 hc.2)]
      rcases (by omega : k.val = 2 * r - 2 ∨ k.val = 2 * r - 1) with h | h
      · rw [h, if_neg (by omega : ¬ 2 * r - 2 = r - 2),
          if_neg (by omega : ¬ 2 * r - 2 = r - 1),
          if_pos rfl, if_neg (by omega : ¬ 2 * r - 2 = 2 * r - 1)]
        rw [show 2 * r - 2 + 1 = 2 * (r - 1) + 1 by omega, neg_one_pow_two_mul_add_one]
        ring
      · rw [h, if_neg (by omega : ¬ 2 * r - 1 = r - 2),
          if_neg (by omega : ¬ 2 * r - 1 = r - 1),
          if_neg (by omega : ¬ 2 * r - 1 = 2 * r - 2), if_pos rfl]
        rw [show 2 * r - 1 + 1 = 2 * r by omega, neg_one_pow_two_mul]
        ring

lemma add_ite_mul (a b c d : ZMod p) (c1 c2 : Prop) [Decidable c1] [Decidable c2] :
    (a + (if c1 then b else 0) + (if c2 then c else 0)) * d =
      a * d + (if c1 then b * d else 0) + (if c2 then c * d else 0) := by
  split_ifs <;> ring

/-! ## Sums supported on a single index -/

lemma sum_ite_val_mul (m : ℕ) (hm : m < 2 * r) (c : ZMod p) (g : Fin (2 * r) → ZMod p) :
    (∑ k : Fin (2 * r), (if k.val = m then c else 0) * g k) = c * g ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 * r))]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (fun hc => hb (Fin.ext hc)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The certificate -/

/-- Lorch §4, equation (3), for the matrix with the paper's correction columns. -/
theorem mulVec_LorchM_delta (hr : 2 ≤ r) :
    Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) =
      (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1) := by
  funext i
  have hF : ∀ k : Fin (2 * r),
      (if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) * (Ltilde r i k : ZMod p) else 0) =
      (if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0) *
        (Ltilde r i k : ZMod p) := by
    intro k; by_cases h : k.val + 3 ≤ r <;> simp [h]
  have hL : ∀ k : Fin (2 * r),
      (if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then
          (-1 : ZMod p) ^ (2 * r - k.val) * (Ltilde r i k : ZMod p) else 0) =
      (if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then (-1 : ZMod p) ^ (2 * r - k.val) else 0) *
        (Ltilde r i k : ZMod p) := by
    intro k; by_cases h : r ≤ k.val ∧ k.val + 3 ≤ 2 * r <;> simp [h]
  have h1 : (∑ j : Fin (2 * r),
        (if j.val = r - 1 then corrFirst (p := p) r i * delta (p := p) r j else 0)) =
      corrFirst (p := p) r i := by
    rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin (2 * r))]
    · rw [if_pos rfl, delta_left_special hr, mul_one]
    · intro b _ hb
      rw [if_neg (fun hc => hb (Fin.ext hc))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : (∑ j : Fin (2 * r),
        (if j.val = 2 * r - 1 then corrLast (p := p) r i * delta (p := p) r j else 0)) =
      corrLast (p := p) r i := by
    rw [Finset.sum_eq_single (⟨2 * r - 1, by omega⟩ : Fin (2 * r))]
    · rw [if_pos rfl, delta_right_special hr, mul_one]
    · intro b _ hb
      rw [if_neg (fun hc => hb (Fin.ext hc))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hstep : (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r)) i =
      ∑ k : Fin (2 * r), ((delta (p := p) r k +
          (if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0) +
          (if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then
            (-1 : ZMod p) ^ (2 * r - k.val) else 0)) * (Ltilde r i k : ZMod p)) := by
    rw [Matrix.mulVec, dotProduct]
    have hexp : ∀ j : Fin (2 * r),
        ((LorchM (p := p) r) i j * delta (p := p) r j) =
        ((Ltilde r i j : ZMod p) * delta (p := p) r j +
          (if j.val = r - 1 then corrFirst (p := p) r i * delta (p := p) r j else 0) +
          (if j.val = 2 * r - 1 then corrLast (p := p) r i * delta (p := p) r j else 0)) := by
      intro j
      simp only [LorchM]
      exact add_ite_mul _ _ _ _ _ _
    rw [Finset.sum_congr rfl (fun j _ => hexp j)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
    rw [corrFirst, corrLast]
    rw [Finset.sum_congr rfl (fun k _ => hF k), Finset.sum_congr rfl (fun k _ => hL k)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hstep]
  have hcoef : (∑ k : Fin (2 * r), ((delta (p := p) r k +
          (if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0) +
          (if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then
            (-1 : ZMod p) ^ (2 * r - k.val) else 0)) * (Ltilde r i k : ZMod p))) =
      ∑ k : Fin (2 * r), (((if k.val = r - 2 then (-1 : ZMod p) else 0) +
        (if k.val = r - 1 then 1 else 0) + (if k.val = 2 * r - 2 then (-1 : ZMod p) else 0) +
        (if k.val = 2 * r - 1 then 1 else 0)) * (Ltilde r i k : ZMod p)) :=
    Finset.sum_congr rfl (fun k _ => by rw [delta_coeff hr k])
  rw [hcoef]
  simp only [add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_ite_val_mul (p := p) (r - 2) (by omega) (-1),
    sum_ite_val_mul (p := p) (r - 1) (by omega) 1,
    sum_ite_val_mul (p := p) (2 * r - 2) (by omega) (-1),
    sum_ite_val_mul (p := p) (2 * r - 1) (by omega) 1]
  simp only [neg_one_mul, one_mul]
  have hcast : (-((Ltilde r i ⟨r - 2, by omega⟩ : ZMod p)) +
        (Ltilde r i ⟨r - 1, by omega⟩ : ZMod p) +
        (-((Ltilde r i ⟨2 * r - 2, by omega⟩ : ZMod p))) +
        (Ltilde r i ⟨2 * r - 1, by omega⟩ : ZMod p)) =
      ((if i.val = 0 then 1 else 0) + (if i.val = r then 1 else 0) : ZMod p) := by
    have h := four_columns hr i
    have h' := congrArg (fun z : ℤ => (z : ZMod p)) h
    push_cast at h'
    simpa only [sub_eq_add_neg] using h'
  rw [hcast]
  have hR : ((Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1 : Fin (2 * r) → ZMod p)) i =
      ((if i.val = 0 then 1 else 0) + (if i.val = r then 1 else 0) : ZMod p) := by
    rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    by_cases h0 : i.val = 0
    · have hi0 : i = (⟨0, by omega⟩ : Fin (2 * r)) := Fin.ext (by simpa using h0)
      rw [if_pos hi0, if_pos h0]
      by_cases hr' : i.val = r
      · have hir : i = (⟨r, by omega⟩ : Fin (2 * r)) := Fin.ext (by simpa using hr')
        rw [if_pos hir, if_pos hr']
      · rw [if_neg (fun hc => hr' (by rw [hc])), if_neg hr']
    · rw [if_neg (fun hc => h0 (by rw [hc])), if_neg h0]
      by_cases hr' : i.val = r
      · have hir : i = (⟨r, by omega⟩ : Fin (2 * r)) := Fin.ext (by simpa using hr')
        rw [if_pos hir, if_pos hr']
      · rw [if_neg (fun hc => hr' (by rw [hc])), if_neg hr']
  rw [hR]

/-- The repaired δ-certificate: `M · δ = e_1 + e_{r+1}` and `δ` is nowhere zero. -/
theorem lorchM_delta_certificate (hr : 2 ≤ r) :
    (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) =
        (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
          Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1)) ∧
      (∀ k : Fin (2 * r), delta (p := p) r k ≠ 0) :=
  ⟨mulVec_LorchM_delta hr, fun k => delta_ne_zero k⟩

/-! ## Cross-checks against the matrices printed in the paper

These show that `LorchM` is literally Lorch's `M`, not merely a matrix that
happens to satisfy the certificate. -/

/-- Lorch's equation (1): `p = 2`, `r = 3`. -/
example : LorchM (p := 2) 3 =
    (!![1, 1, 0, 1, 1, 1; 0, 0, 0, 0, 1, 1; 0, 0, 0, 1, 1, 0; 1, 1, 1, 1, 1, 0;
      0, 1, 1, 0, 0, 0; 1, 1, 0, 0, 0, 0] : Matrix (Fin 6) (Fin 6) (ZMod 2)) := by
  decide

/-- Lorch's equation (2): `p = 3`, `r = 2`. -/
example : LorchM (p := 3) 2 =
    (!![2, 2, 2, 0; 0, 0, 1, 1; 2, 0, 2, 2; 1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) (ZMod 3)) := by
  decide

end TypeP
end MagicSquares

/-! ## The submitted target

The statement is copied verbatim from `Theorems/Delta_certificate_v3.lean`, whose
only import is `Definitions.Def_LorchLinear_v3`; `solution` below has exactly the
binder structure `{p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)` of that draft. -/

open MagicSquares.TypeP

variable {p r : ℕ} [Fact p.Prime]

/-- `MagicSquares.TypeP.LorchM_delta_certificate_v3`: Lorch §4 equation (3) for the
repaired matrix `M` of `Definitions.Def_LorchLinear_v3`, for every prime `p` and
every `r ≥ 2`: `M · δ = e₁ + e_{r+1}` and `δ` has no zero coordinate. -/
theorem solution (hr : 2 ≤ r) :
    (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) =
      (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1)) ∧
      (∀ k : Fin (2 * r), delta (p := p) r k ≠ 0) :=
  MagicSquares.TypeP.lorchM_delta_certificate hr

/-- Literal restatement of the target declaration
`MagicSquares.TypeP.LorchM_delta_certificate_v3` (transcribed character for
character from `Theorems/Delta_certificate_v3.lean`), to certify the binder
structure and conclusion of `solution`. -/
example : ∀ {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r),
    (Matrix.mulVec (MagicSquares.TypeP.LorchM (p := p) r)
        (MagicSquares.TypeP.delta (p := p) r) =
      (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1)) ∧
      (∀ k : Fin (2 * r), MagicSquares.TypeP.delta (p := p) r k ≠ 0) := by
  intro p r _ hr
  exact solution hr

#print axioms solution
