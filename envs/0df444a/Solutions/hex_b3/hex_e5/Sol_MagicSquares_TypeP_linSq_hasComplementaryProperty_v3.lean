-- Prove2me | solution 1 for MagicSquares.TypeP.linSq_hasComplementaryProperty_v3
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:30:41.955201+00:00
-- url     : https://prove2.me/submissions/9dd34d68-3db9-4d19-94a3-72f1725533b2

/-
Lorch, *Linear Type-p Most-Perfect Squares* (arXiv:1712.09600v1), Lemma 4.2,
for the source-corrected matrix `M` of `Definitions.Def_LorchLinear_v3`.

For every prime `p` and every `r ≥ 2`, the square `linSq r M` of order `p ^ r`
built from `M` (the `M⁻¹`-image of the location digits) has the complementary
property: the `p` entries on each broken main diagonal, taken `p ^ (r-1)` apart,
sum to `p (p ^ (2r) - 1) / 2`.

Proof route.  `p ^ r / p = p ^ (r-1)`, and adding `k * p ^ (r-1)` changes only the
most significant base-`p` digit, i.e. entries `0` and `r` of `locVec`.  Hence the
location vectors along a complementary diagonal are `v + k (e_1 + e_{r+1})`, and by
linearity of `M⁻¹` the inverse location vectors are `u + k δ`, where
`M δ = e_1 + e_{r+1}` is the certificate of §4 equation (3).  The digit-orbit
identity sums the `symVal` of that orbit to `p (p ^ (2r) - 1)`.

The technical lemmas of parts 1--3 are the verified helper developments for the
δ-certificate, for the nonsingularity of `M` (needed only to know `M⁻¹ M = 1`),
and for the orbit identity; they are reproduced here so that this file is
standalone and imports nothing but the definition module.  The (separately
verified) naturalness statement for `linSq r M` is *not* reproduced: nothing in
this proof uses it.
-/
import Definitions.hex_af.hex_20.Def_LorchLinear_v3

set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace MagicSquares
namespace TypeP

open Finset

variable {p r : ℕ} [Fact p.Prime]

/-! ## Part 1: the δ-certificate `M δ = e_1 + e_{r+1}` -/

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

/-! ## Part 2: nonsingularity of the matrix `M` -/

/-! ## Part 3: nonsingularity of `LorchM` -/

/-- Coefficients of the first correction column, as a vector: the v3 support
`k + 3 ≤ r`, with sign exponent `r - k`. -/
noncomputable def vFirst (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0

/-- Coefficients of the last correction column, as a vector: the v3 support
`r ≤ k ∧ k + 3 ≤ 2 r`, with sign exponent `2 r - k`. -/
noncomputable def vLast (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then (-1 : ZMod p) ^ (2 * r - k.val) else 0

/-- The unipotent matrix of the two elementary column operations defining `LorchM`. -/
noncomputable def Tmat (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p) :=
  fun k j => (if k = j then 1 else 0) + (if j.val = r - 1 then vFirst (p := p) r k else 0) +
    (if j.val = 2 * r - 1 then vLast (p := p) r k else 0)

/-- The first correction sum is the matrix–vector product with `vFirst`. -/
theorem sum_mul_vFirst (i : Fin (2 * r)) :
    (∑ k : Fin (2 * r), (Ltilde r i k : ZMod p) * vFirst (p := p) r k) =
      corrFirst (p := p) r i := by
  rw [corrFirst]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vFirst]
  by_cases hk : k.val + 3 ≤ r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- The last correction sum is the matrix–vector product with `vLast`. -/
theorem sum_mul_vLast (i : Fin (2 * r)) :
    (∑ k : Fin (2 * r), (Ltilde r i k : ZMod p) * vLast (p := p) r k) =
      corrLast (p := p) r i := by
  rw [corrLast]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vLast]
  by_cases hk : r ≤ k.val ∧ k.val + 3 ≤ 2 * r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- A sum of a conditionally constant family. -/
theorem sum_ite_const {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι]
    (c : Prop) [Decidable c] (f : ι → M) :
    (∑ i, if c then f i else 0) = if c then ∑ i, f i else 0 := by
  by_cases hc : c <;> simp [hc]

/-- `LorchM` is `L̃` followed by the two elementary column operations. -/
theorem LorchM_eq_mul :
    LorchM (p := p) r = (Ltilde r).map (Int.cast : ℤ → ZMod p) * Tmat (p := p) r := by
  ext i j
  have hstep : ∀ k : Fin (2 * r), ((Ltilde r).map (Int.cast : ℤ → ZMod p)) i k *
      Tmat (p := p) r k j =
      (if k = j then (Ltilde r i k : ZMod p) else 0) +
        (if j.val = r - 1 then (Ltilde r i k : ZMod p) * vFirst (p := p) r k else 0) +
        (if j.val = 2 * r - 1 then (Ltilde r i k : ZMod p) * vLast (p := p) r k else 0) := by
    intro k
    rw [Matrix.map_apply, Tmat]
    by_cases h1 : k = j
    · rw [h1]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> ring
    · simp only [h1, if_false, zero_add]
      split_ifs <;> ring
  have hs1 : (∑ k : Fin (2 * r), (if k = j then (Ltilde r i k : ZMod p) else (0 : ZMod p))) =
      (Ltilde r i j : ZMod p) := by
    rw [Finset.sum_ite_eq']
    simp
  have hs2 : (∑ k : Fin (2 * r),
        (if j.val = r - 1 then (Ltilde r i k : ZMod p) * vFirst (p := p) r k else (0 : ZMod p))) =
      (if j.val = r - 1 then corrFirst (p := p) r i else 0) := by
    rw [sum_ite_const (M := ZMod p)]
    by_cases h : j.val = r - 1
    · simp only [if_pos h, sum_mul_vFirst]
    · simp only [if_neg h]
  have hs3 : (∑ k : Fin (2 * r),
        (if j.val = 2 * r - 1 then (Ltilde r i k : ZMod p) * vLast (p := p) r k else (0 : ZMod p))) =
      (if j.val = 2 * r - 1 then corrLast (p := p) r i else 0) := by
    rw [sum_ite_const (M := ZMod p)]
    by_cases h : j.val = 2 * r - 1
    · simp only [if_pos h, sum_mul_vLast]
    · simp only [if_neg h]
  simp only [LorchM, Matrix.mul_apply]
  rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    hs1, hs2, hs3]

/-- The all-ones vector of the two special rows of `L̃`. -/
noncomputable def wvec (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun i => if i.val = 0 ∨ i.val = r then 1 else 0

/-- Extension of a vector on `Fin (2 * r)` to all natural numbers by zero. -/
noncomputable def Zext (y : Fin (2 * r) → ZMod p) (m : ℕ) : ZMod p :=
  if h : m < 2 * r then y ⟨m, h⟩ else 0

theorem Zext_of_lt {y : Fin (2 * r) → ZMod p} {m : ℕ} (h : m < 2 * r) :
    Zext y m = y ⟨m, h⟩ := by
  simp only [Zext, dif_pos h]

theorem Ltilde_cast (i j : Fin (2 * r)) :
    ((Ltilde r i j : ℤ) : ZMod p) =
      ((Lfull r i j : ℕ) : ZMod p) - (wvec (p := p) r i) := by
  by_cases h : i.val = 0 ∨ i.val = r <;> simp [Ltilde, wvec, h]

/-- `L̃` acts as `Lfull` minus a multiple of the two special rows. -/
theorem Ltilde_mulVec (y : Fin (2 * r) → ZMod p) :
    Matrix.mulVec ((Ltilde r).map (Int.cast : ℤ → ZMod p)) y =
      Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y -
        (∑ j, y j) • wvec (p := p) r := by
  ext i
  have hterm : ∀ j : Fin (2 * r), ((Ltilde r i j : ℤ) : ZMod p) * y j =
      ((Lfull r i j : ℕ) : ZMod p) * y j - wvec (p := p) r i * y j := by
    intro j
    rw [Ltilde_cast]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.map_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- A sum of the terms of a sequence above a threshold, reindexed from zero. -/
theorem sum_range_ite_ge {M : Type*} [AddCommMonoid M] {n a : ℕ} (ha : a ≤ n) (f : ℕ → M) :
    (∑ j ∈ range n, (if a ≤ j then f j else 0)) = ∑ j ∈ range (n - a), f (a + j) := by
  have hn : n = a + (n - a) := (Nat.add_sub_cancel' ha).symm
  conv_lhs => rw [hn]
  rw [Finset.sum_range_add]
  have hz : (∑ i ∈ range a, (if a ≤ i then f i else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hlt : ¬ (a ≤ i) := by have := Finset.mem_range.mp hi; omega
    simp [hlt]
  rw [hz, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Nat.le_add_right]

/-- The suffix-sum certificate: a family of prescribed suffix sums pins down a vector. -/
theorem suffix_cert {W : ℕ → ZMod p} {c : ZMod p} (hr : 2 ≤ r)
    (h : ∀ i : ℕ, i < r →
      (∑ j ∈ range r, (if r - 1 - i ≤ j then W j else (0 : ZMod p))) = if i = 0 then c else 0) :
    W (r - 1) = c ∧ W (r - 2) = -c ∧ (∀ m : ℕ, m + 3 ≤ r → W m = 0) ∧
      (∑ j ∈ range r, W j) = 0 := by
  have hS : ∀ i : ℕ, i < r →
      (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) = if i = 0 then c else 0 := by
    intro i hi
    have e1 : r - (r - 1 - i) = i + 1 := by omega
    rw [← h i hi, sum_range_ite_ge (a := r - 1 - i) (by omega) W, e1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_comm]
  have hSzero : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ r - 1 →
      (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) = 0 := by
    intro i hi1 hi2
    have := hS i (by omega)
    simpa [show i ≠ 0 from by omega] using this
  have hSzero' : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ r →
      (∑ j ∈ range (i + 2), W (j + (r - 2 - i))) = 0 := by
    intro i hi1 hi2
    have h1 := hS (i + 1) (by omega)
    rw [if_neg (by omega : ¬ (i + 1 = 0))] at h1
    rw [show i + 1 + 1 = i + 2 from by omega,
      show r - 1 - (i + 1) = r - 2 - i from by omega] at h1
    exact h1
  have hstep : ∀ i : ℕ, i + 2 ≤ r →
      (∑ j ∈ range (i + 2), W (j + (r - 2 - i))) =
        (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) + W (r - 2 - i) := by
    intro i hi
    rw [show i + 2 = (i + 1) + 1 from rfl, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      omega
    · simp
  have h0' : W (r - 1) = c := by
    have h := hS 0 (by omega)
    rw [if_pos rfl, Finset.sum_range_one] at h
    simpa using h
  have h1' : W (r - 2) = -c := by
    have h := hS 1 (by omega)
    rw [if_neg (by omega : ¬ (1 : ℕ) = 0), Finset.sum_range_succ, Finset.sum_range_one] at h
    have e1 : r - 1 - 1 = r - 2 := by omega
    rw [e1] at h
    have e2 : 1 + (r - 2) = r - 1 := by omega
    rw [e2, h0', Nat.zero_add] at h
    linear_combination h
  have hmid : ∀ m : ℕ, m + 3 ≤ r → W m = 0 := by
    intro m hm
    have hAG : 1 ≤ r - 2 - m := by omega
    have hST := hstep (r - 2 - m) (by omega)
    rw [hSzero' (r - 2 - m) hAG (by omega), hSzero (r - 2 - m) hAG (by omega)] at hST
    have e1 : r - 2 - (r - 2 - m) = m := by omega
    rw [e1, zero_add] at hST
    exact hST.symm
  have hsum : (∑ j ∈ range r, W j) = 0 := by
    have hz : (∑ j ∈ range (r - 2), W j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have := Finset.mem_range.mp hj
      exact hmid j (by omega)
    rw [show r = (r - 1) + 1 from by omega, Finset.sum_range_succ, h0',
      show r - 1 = (r - 2) + 1 from by omega, Finset.sum_range_succ, h1', hz]
    ring
  exact ⟨h0', h1', hmid, hsum⟩

/-- Split-ring a range sum of length `2 r` into its two halves. -/
theorem sum_range_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ j ∈ range (2 * r), f j) = (∑ j ∈ range r, f j) + ∑ j ∈ range r, f (r + j) := by
  rw [show 2 * r = r + r from by ring, Finset.sum_range_add]

/-- Entries of the rows above the diagonal staircase in `Lfull`. -/
theorem Lfull_apply_first (i : Fin r) {i2 : Fin (2 * r)} (hi : i2.val = i.val) (j : Fin (2 * r)) :
    (Lfull r i2 j : ℕ) = if 2 * r - i.val - 1 ≤ j.val then 1 else 0 := by
  by_cases hc : 2 * r - i.val - 1 ≤ j.val
  · have hcond : (i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r) := by
      left
      exact ⟨by omega, by omega, by omega⟩
    rw [Lfull, if_pos hcond, if_pos hc]
  · have hcond : ¬ ((i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r)) := by
      rintro (⟨-, hj, h⟩ | ⟨_, -, -⟩) <;> omega
    rw [Lfull, if_neg hcond, if_neg hc]

/-- Entries of the rows below the diagonal staircase in `Lfull`. -/
theorem Lfull_apply_second (i : Fin r) {i2 : Fin (2 * r)} (hi : i2.val = r + i.val)
    (j : Fin (2 * r)) :
    (Lfull r i2 j : ℕ) = if (j.val < r ∧ r - i.val - 1 ≤ j.val) then 1 else 0 := by
  by_cases hc : j.val < r ∧ r - i.val - 1 ≤ j.val
  · have hcond : (i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r) := by
      right
      exact ⟨by omega, hc.1, by omega⟩
    rw [Lfull, if_pos hcond, if_pos hc]
  · have hcond : ¬ ((i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r)) := by
      rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩) <;> omega
    rw [Lfull, if_neg hcond, if_neg hc]

/-- The two families of suffix sums read off from `Lfull`. -/
theorem Lfull_row_sums (hr : 2 ≤ r) {y : Fin (2 * r) → ZMod p} {c : ZMod p}
    (hfull : Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y = c • wvec (p := p) r) :
    (∀ i : Fin r, (∑ j' ∈ range r, (if r - 1 - i.val ≤ j' then Zext y (r + j')
        else (0 : ZMod p))) = if i.val = 0 then c else 0) ∧
    (∀ i : Fin r, (∑ j' ∈ range r, (if r - 1 - i.val ≤ j' then Zext y j'
        else (0 : ZMod p))) = if i.val = 0 then c else 0) := by
  have hrow : ∀ (i2 : Fin (2 * r)) (i : Fin r), (i2.val = i.val ∨ i2.val = r + i.val) →
      (Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y) i2 =
        ((if i.val = 0 then c else 0) : ZMod p) := by
    intro i2 i hi
    rw [hfull]
    simp only [Pi.smul_apply, smul_eq_mul, wvec]
    rcases hi with hi | hi
    · rw [hi]
      have h1 : ¬ (i.val = r) := by omega
      by_cases h0 : i.val = 0 <;> simp [h0, h1]
    · rw [hi]
      have h1 : ¬ (r + i.val = 0) := by omega
      by_cases h0 : i.val = 0
      · simp [h0]
      · have h2 : ¬ (r + i.val = r) := by omega
        simp [h0, h2]
  constructor
  · intro i
    have h := hrow ⟨i.val, by omega⟩ i (Or.inl rfl)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    rw [← h]
    have step1 : (∑ j : Fin (2 * r), ((Lfull r ⟨i.val, by omega⟩ j : ℕ) : ZMod p) * y j) =
        ∑ j : Fin (2 * r),
          (if h : (j : ℕ) < 2 * r then
            ((Lfull r ⟨i.val, by omega⟩ ⟨(j : ℕ), h⟩ : ℕ) : ZMod p) * y ⟨(j : ℕ), h⟩ else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dif_pos j.isLt]
    rw [step1, Fin.sum_univ_eq_sum_range
      (fun m => if h : m < 2 * r then
        ((Lfull r ⟨i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) (2 * r)]
    have step3 : ∀ m : ℕ, (if h : m < 2 * r then
        ((Lfull r ⟨i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) =
        (if 2 * r - i.val - 1 ≤ m then Zext y m else (0 : ZMod p)) := by
      intro m
      by_cases hm : m < 2 * r
      · rw [dif_pos hm, Lfull_apply_first i rfl ⟨m, hm⟩, Zext_of_lt hm]
        by_cases hc : 2 * r - i.val - 1 ≤ m <;> simp [hc]
      · rw [dif_neg hm]
        have hx : 2 * r - i.val - 1 ≤ m := by omega
        have hZ : Zext y m = 0 := by simp only [Zext, dif_neg hm]
        simp [hx, hZ]
    rw [Finset.sum_congr rfl (fun m _ => step3 m), sum_range_two]
    have hz : (∑ j ∈ range r, (if 2 * r - i.val - 1 ≤ j then Zext y j else (0 : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j < r := Finset.mem_range.mp hj
      have hc : ¬ (2 * r - i.val - 1 ≤ j) := by omega
      simp [hc]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have key : (2 * r - i.val - 1 ≤ r + j) ↔ (r - 1 - i.val ≤ j) := by omega
    by_cases hc : r - 1 - i.val ≤ j
    · rw [if_pos hc, if_pos (key.mpr hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (key.mp hh))]
  · intro i
    have h := hrow ⟨r + i.val, by omega⟩ i (Or.inr rfl)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    rw [← h]
    have step1 : (∑ j : Fin (2 * r), ((Lfull r ⟨r + i.val, by omega⟩ j : ℕ) : ZMod p) * y j) =
        ∑ j : Fin (2 * r),
          (if h : (j : ℕ) < 2 * r then
            ((Lfull r ⟨r + i.val, by omega⟩ ⟨(j : ℕ), h⟩ : ℕ) : ZMod p) * y ⟨(j : ℕ), h⟩ else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dif_pos j.isLt]
    rw [step1, Fin.sum_univ_eq_sum_range
      (fun m => if h : m < 2 * r then
        ((Lfull r ⟨r + i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) (2 * r)]
    have step3 : ∀ m : ℕ, (if h : m < 2 * r then
        ((Lfull r ⟨r + i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) =
        (if (m < r ∧ r - i.val - 1 ≤ m) then Zext y m else (0 : ZMod p)) := by
      intro m
      by_cases hm : m < 2 * r
      · rw [dif_pos hm, Lfull_apply_second i rfl ⟨m, hm⟩, Zext_of_lt hm]
        by_cases hc : (m < r ∧ r - i.val - 1 ≤ m) <;> simp [hc]
      · rw [dif_neg hm]
        have hc : ¬ (m < r ∧ r - i.val - 1 ≤ m) := by omega
        simp [hc, Zext, hm]
    rw [Finset.sum_congr rfl (fun m _ => step3 m), sum_range_two]
    have hz : (∑ j ∈ range r, (if (r + j < r ∧ r - i.val - 1 ≤ r + j) then Zext y (r + j)
        else (0 : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hc : ¬ (r + j < r) := by omega
      simp [hc]
    have htop : (∑ j ∈ range r, (if (j < r ∧ r - i.val - 1 ≤ j) then Zext y j
        else (0 : ZMod p))) =
        ∑ j ∈ range r, (if r - 1 - i.val ≤ j then Zext y j else (0 : ZMod p)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < r := Finset.mem_range.mp hj
      have e : r - i.val - 1 = r - 1 - i.val := by omega
      simp only [hj', true_and, e]
    rw [htop, hz, add_zero]

/-- A sum selecting a single index by its value. -/
theorem sum_ite_fin_val {M : Type*} [AddCommMonoid M] {n : ℕ} (a : ℕ) (ha : a < n)
    (f : Fin n → M) :
    (∑ j : Fin n, (if j.val = a then f j else 0)) = f ⟨a, ha⟩ := by
  have hstep : ∀ j : Fin n, (if j.val = a then f j else 0) =
      (if j = (⟨a, ha⟩ : Fin n) then f j else 0) := by
    intro j
    by_cases h : j = ⟨a, ha⟩
    · simp [h]
    · have h' : j.val ≠ a := by
        intro hh
        exact h (Fin.ext hh)
      simp [h, h']
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_ite_eq']
  simp

/-- The action of the unipotent matrix `Tmat`. -/
theorem Tmat_mulVec (x : Fin (2 * r) → ZMod p) (k : Fin (2 * r)) (hr : 2 ≤ r) :
    (Matrix.mulVec (Tmat (p := p) r) x) k =
      x k + vFirst (p := p) r k * x ⟨r - 1, by omega⟩ +
        vLast (p := p) r k * x ⟨2 * r - 1, by omega⟩ := by
  have h1 : (∑ j : Fin (2 * r), (if k = j then (1 : ZMod p) else 0) * x j) = x k := by
    have hstep : ∀ j : Fin (2 * r), (if k = j then (1 : ZMod p) else 0) * x j =
        (if j = k then x j else 0) := by
      intro j
      by_cases h : j = k
      · simp [h]
      · have h' : k ≠ j := fun hh => h hh.symm
        simp [h, h']
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_ite_eq']
    simp
  have h2 : (∑ j : Fin (2 * r),
      (if j.val = r - 1 then vFirst (p := p) r k else (0 : ZMod p)) * x j) =
      vFirst (p := p) r k * x ⟨r - 1, by omega⟩ := by
    have hstep : ∀ j : Fin (2 * r),
        (if j.val = r - 1 then vFirst (p := p) r k else (0 : ZMod p)) * x j =
        (if j.val = r - 1 then vFirst (p := p) r k * x j else (0 : ZMod p)) := by
      intro j
      by_cases h : j.val = r - 1 <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hstep j),
      sum_ite_fin_val (r - 1) (n := 2 * r) (by omega) (fun j => vFirst (p := p) r k * x j)]
  have h3 : (∑ j : Fin (2 * r),
      (if j.val = 2 * r - 1 then vLast (p := p) r k else (0 : ZMod p)) * x j) =
      vLast (p := p) r k * x ⟨2 * r - 1, by omega⟩ := by
    have hstep : ∀ j : Fin (2 * r),
        (if j.val = 2 * r - 1 then vLast (p := p) r k else (0 : ZMod p)) * x j =
        (if j.val = 2 * r - 1 then vLast (p := p) r k * x j else (0 : ZMod p)) := by
      intro j
      by_cases h : j.val = 2 * r - 1 <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hstep j),
      sum_ite_fin_val (2 * r - 1) (n := 2 * r) (by omega) (fun j => vLast (p := p) r k * x j)]
  have hsplit : ∀ j : Fin (2 * r), (((if k = j then (1 : ZMod p) else 0) +
      (if j.val = r - 1 then vFirst (p := p) r k else 0) +
      (if j.val = 2 * r - 1 then vLast (p := p) r k else 0)) * x j) =
      (if k = j then (1 : ZMod p) else 0) * x j +
        (if j.val = r - 1 then vFirst (p := p) r k else 0) * x j +
        (if j.val = 2 * r - 1 then vLast (p := p) r k else 0) * x j := by
    intro j
    ring
  simp only [Matrix.mulVec, dotProduct, Tmat]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1, h2, h3]

/-- `LorchM` has trivial kernel. -/
theorem LorchM_kernel (hr : 2 ≤ r) {x : Fin (2 * r) → ZMod p}
    (hx : Matrix.mulVec (LorchM (p := p) r) x = 0) : x = 0 := by
  set y : Fin (2 * r) → ZMod p := Matrix.mulVec (Tmat (p := p) r) x with hy
  have hL : Matrix.mulVec ((Ltilde r).map (Int.cast : ℤ → ZMod p)) y = 0 := by
    rw [hy, Matrix.mulVec_mulVec, ← LorchM_eq_mul]
    exact hx
  have hfull : Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y =
      (∑ j, y j) • wvec (p := p) r := by
    have h := Ltilde_mulVec (p := p) (r := r) y
    rw [hL] at h
    exact sub_eq_zero.mp h.symm
  obtain ⟨hfam1, hfam2⟩ := Lfull_row_sums (p := p) hr hfull
  have cert1 := suffix_cert (p := p) (r := r) hr (W := fun m => Zext y (r + m))
    (c := ∑ j, y j) (fun i hi => hfam1 ⟨i, hi⟩)
  obtain ⟨A1, B1, C1, D1⟩ := cert1
  have cert2 := suffix_cert (p := p) (r := r) hr (W := fun m => Zext y m)
    (c := ∑ j, y j) (fun i hi => hfam2 ⟨i, hi⟩)
  obtain ⟨A2, B2, C2, D2⟩ := cert2
  have E1 : Zext y (2 * r - 1) = ∑ j, y j := by
    rw [show r + (r - 1) = 2 * r - 1 from by omega] at A1
    exact A1
  have E2 : Zext y (2 * r - 2) = -(∑ j, y j) := by
    rw [show r + (r - 2) = 2 * r - 2 from by omega] at B1
    exact B1
  have hc0 : (∑ j : Fin (2 * r), y j) = 0 := by
    have h1 : (∑ j : Fin (2 * r), y j) = ∑ j : Fin (2 * r), Zext y (j : ℕ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Zext_of_lt j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => Zext y j) (2 * r), sum_range_two, D2, D1,
      add_zero]
  have hZ : ∀ m : ℕ, m < 2 * r → Zext y m = 0 := by
    intro m hm
    by_cases h1 : m + 3 ≤ r
    · exact C2 m h1
    by_cases h2 : r ≤ m
    · by_cases h3 : m + 3 ≤ 2 * r
      · have h4 := C1 (m - r) (by omega)
        rwa [Nat.add_sub_cancel' h2] at h4
      · have hm' : m = 2 * r - 2 ∨ m = 2 * r - 1 := by omega
        rcases hm' with h | h
        · simp [h, E2, hc0]
        · simp [h, E1, hc0]
    · have hm' : m = r - 2 ∨ m = r - 1 := by omega
      rcases hm' with h | h
      · simp [h, B2, hc0]
      · simp [h, A2, hc0]
  have hy0 : y = 0 := by
    funext i
    have h := hZ i.val i.isLt
    rw [Zext_of_lt i.isLt] at h
    simpa using h
  have hTx : Matrix.mulVec (Tmat (p := p) r) x = 0 := by
    rw [← hy]
    exact hy0
  have hx1 : x ⟨r - 1, by omega⟩ = 0 := by
    have h := Tmat_mulVec (p := p) (r := r) x ⟨r - 1, by omega⟩ hr
    rw [hTx] at h
    simp only [Pi.zero_apply, vFirst, vLast] at h
    have e1 : ¬ ((⟨r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ r) := by
      simp only [Fin.val_mk]; omega
    have e2 : ¬ (r ≤ (⟨r - 1, by omega⟩ : Fin (2 * r)).val ∧
        (⟨r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ 2 * r) := by
      simp only [Fin.val_mk]; omega
    simp only [e1, e2, if_false, zero_mul, add_zero] at h
    exact h.symm
  have hx2 : x ⟨2 * r - 1, by omega⟩ = 0 := by
    have h := Tmat_mulVec (p := p) (r := r) x ⟨2 * r - 1, by omega⟩ hr
    rw [hTx] at h
    have e1 : ¬ ((⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ r) := by
      simp only [Fin.val_mk]; omega
    have e2 : ¬ (r ≤ (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val ∧
        (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ 2 * r) := by
      simp only [Fin.val_mk]; omega
    simp only [vFirst, vLast, e1, e2, if_false, zero_mul, add_zero] at h
    exact h.symm
  funext k
  have h := Tmat_mulVec (p := p) (r := r) x k hr
  rw [hTx] at h
  rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero] at h
  exact h.symm

/-- `LorchM` is nonsingular. -/
theorem LorchM_det_ne_zero (hr : 2 ≤ r) : (LorchM (p := p) r).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVec (LorchM (p := p) r)) := by
    intro x x' h
    have hsub : Matrix.mulVec (LorchM (p := p) r) (x - x') = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have h0 := LorchM_kernel (p := p) hr hsub
    exact sub_eq_zero.mp h0
  have hu : IsUnit (LorchM (p := p) r) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hud : IsUnit (LorchM (p := p) r).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact isUnit_iff_ne_zero.mp hud


/-! ## Part 3: the digit-orbit identity -/


/-- `ZMod n` is the same as `Fin n` (via the canonical representative). -/
def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := by
    ext
    exact ZMod.val_natCast_of_lt i.isLt

/-- Summing over `ZMod n` is summing over `range n` of the natural representatives. -/
lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : ZMod n → M) : (∑ x : ZMod n, f x) = ∑ j ∈ range n, f (j : ZMod n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (j : ZMod n)) n]
  refine Fintype.sum_equiv (zmodEquivFin n) (fun x : ZMod n => f x)
    (fun i : Fin n => f (i.val : ZMod n)) ?_
  intro x
  simp only [zmodEquivFin, Equiv.coe_fn_mk]
  rw [ZMod.natCast_zmod_val]

/-- Twice the sum of the canonical representatives in `ZMod n` is `n * (n - 1)`
(so the half-free form of Gauss' sum). -/
lemma two_mul_sum_zmod_val (n : ℕ) [NeZero n] :
    2 * (∑ x : ZMod n, x.val) = n * (n - 1) := by
  rw [sum_zmod_eq_sum_range n (fun x : ZMod n => x.val)]
  have h : (∑ j ∈ range n, ((j : ZMod n)).val) = ∑ j ∈ range n, j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
  rw [h, Nat.mul_comm, Finset.sum_range_id_mul_two]

/-- Core counting statement for the digit orbits, for a length `m` digit vector. -/
lemma sum_orbit_general_aux (m : ℕ) (u d : Fin m → ZMod p) (hd : ∀ k, d k ≠ 0) :
    2 * (∑ j ∈ range p,
      symVal m (fun k => u k + (j : ZMod p) * d k)) =
      p * (p ^ m - 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  -- Step 1: unfold `symVal` and interchange the two summations.
  have hswap : (∑ j ∈ range p, symVal m (fun k => u k + (j : ZMod p) * d k))
      = ∑ k : Fin m,
          (∑ j ∈ range p, (u k + (j : ZMod p) * d k).val) * p ^ (k : ℕ) := by
    simp only [symVal]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hswap]
  -- Step 2: at each digit position the `p` translated digits run through `ZMod p`.
  have hcol : ∀ k : Fin m,
      (∑ j ∈ range p, (u k + (j : ZMod p) * d k).val)
        = ∑ x : ZMod p, x.val := by
    intro k
    have hz := sum_zmod_eq_sum_range p
      (fun x : ZMod p => (u k + x * d k).val)
    rw [← hz]
    have hinj : Function.Injective (fun x : ZMod p => u k + x * d k) := by
      intro x y hxy
      have h2 : x * d k = y * d k := add_left_cancel hxy
      exact mul_right_cancel₀ (hd k) h2
    have hbij : Function.Bijective (fun x : ZMod p => u k + x * d k) :=
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine Fintype.sum_equiv (Equiv.ofBijective _ hbij)
      (fun x : ZMod p => (u k + x * d k).val) (fun y : ZMod p => y.val) ?_
    intro x
    rfl
  -- Step 3: the geometric sum `(p - 1) * Σ_{k < m} p ^ k = p ^ m - 1`.
  have hgeom : (p - 1) * (∑ k : Fin m, p ^ (k : ℕ)) = p ^ m - 1 := by
    calc (p - 1) * (∑ k : Fin m, p ^ (k : ℕ))
        = (∑ i ∈ range m, p ^ i) * (p - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => p ^ i) m, Nat.mul_comm]
      _ = p ^ m - 1 := geom_sum_mul_of_one_le hp1 m
  calc 2 * (∑ k : Fin m,
        (∑ j ∈ range p, (u k + (j : ZMod p) * d k).val) * p ^ (k : ℕ))
      = ∑ k : Fin m, p * (p - 1) * p ^ (k : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hcol k, ← Nat.mul_assoc, two_mul_sum_zmod_val p]
    _ = p * (p - 1) * (∑ k : Fin m, p ^ (k : ℕ)) := by
        rw [Finset.mul_sum]
    _ = p * ((p - 1) * (∑ k : Fin m, p ^ (k : ℕ))) := by
        rw [Nat.mul_assoc]
    _ = p * (p ^ m - 1) := by rw [hgeom]


/-! ## Part 4: the complementary property

The `p` cells on a broken main diagonal of the square `linSq r M` are the cells
`(i + k p ^ (r-1), j + k p ^ (r-1))` (`k < p`), because `p ^ r / p = p ^ (r-1)`.
Adding `k p ^ (r-1)` and reducing modulo `p ^ r` changes only the most significant
base-`p` digit, i.e. the two entries `0` and `r` of the location vector.  Hence the
location vectors run through the affine line `v + k (e_1 + e_{r+1})`; applying
`M⁻¹` turns that into `u + k δ`, because `M⁻¹ (e_1 + e_{r+1}) = δ` (the certificate
of §4, equation (3), inverted).  The orbit identity then gives the total
`p (p ^ (2r) - 1) / 2`.
-/

lemma prime_pos (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : p.Prime).pos

/-- Extracting the `a`-th base-`p` digit commutes with reduction modulo `p ^ r`. -/
lemma div_mod_pow {a : ℕ} (ha : a < r) (x : ℕ) :
    ((x % p ^ r) / p ^ a) % p = (x / p ^ a) % p := by
  have hp : 0 < p := prime_pos p
  have har : a ≤ r := le_of_lt ha
  set s := x % p ^ r with hs
  set q := x / p ^ r with hq
  have hx : x = p ^ a * (p ^ (r - a) * q) + s := by
    have h1 : p ^ a * p ^ (r - a) = p ^ r := by
      rw [← pow_add, Nat.add_sub_cancel' har]
    have h2 : p ^ r * q + s = x := by
      rw [hq, hs]
      exact Nat.div_add_mod x (p ^ r)
    calc x = p ^ r * q + s := h2.symm
      _ = p ^ a * p ^ (r - a) * q + s := by rw [h1]
      _ = p ^ a * (p ^ (r - a) * q) + s := by rw [Nat.mul_assoc]
  have hdiv : x / p ^ a = p ^ (r - a) * q + s / p ^ a := by
    conv_lhs => rw [hx]
    exact Nat.mul_add_div (pow_pos hp a) _ _
  have hdvd : p ∣ p ^ (r - a) := by
    have h1 : 1 ≤ r - a := by omega
    simpa using pow_dvd_pow p h1
  rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hdvd q), Nat.zero_add,
    Nat.mod_mod]

/-- Cast form of `div_mod_pow`. -/
lemma cast_div_mod_pow {a : ℕ} (ha : a < r) (x : ℕ) :
    (((x % p ^ r) / p ^ a : ℕ) : ZMod p) = ((x / p ^ a : ℕ) : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff', div_mod_pow ha x]

/-- Adding `k * p ^ (r-1)` changes only the top base-`p` digit `r-1`. -/
lemma div_add_shift {a : ℕ} (ha : a < r) (x k : ℕ) :
    (((x + k * p ^ (r - 1)) / p ^ a : ℕ) : ZMod p) =
      ((x / p ^ a : ℕ) : ZMod p) + (if a = r - 1 then (k : ZMod p) else 0) := by
  have hp : 0 < p := prime_pos p
  have har : a ≤ r - 1 := by omega
  set m := k * p ^ (r - 1 - a) with hm
  have hpow : p ^ (r - 1) = p ^ a * p ^ (r - 1 - a) := by
    rw [← pow_add, Nat.add_sub_cancel' har]
  have hsplit : x + k * p ^ (r - 1) = x + p ^ a * m := by
    rw [hpow, hm]; ring
  have hdiv : (x + k * p ^ (r - 1)) / p ^ a = x / p ^ a + m := by
    rw [hsplit]
    exact Nat.add_mul_div_left x m (pow_pos hp a)
  rw [hdiv, Nat.cast_add]
  congr 1
  by_cases hc : a = r - 1
  · rw [if_pos hc, hm, hc]
    simp
  · rw [if_neg hc]
    have h1 : 1 ≤ r - 1 - a := by omega
    have hdvd : p ∣ p ^ (r - 1 - a) := by simpa using pow_dvd_pow p h1
    rw [hm]
    exact (ZMod.natCast_eq_zero_iff (k * p ^ (r - 1 - a)) p).mpr (Dvd.dvd.mul_left hdvd k)

/-- `p ^ r / p = p ^ (r - 1)`: the step of the complementary diagonals. -/
lemma pow_div_self (hr : 1 ≤ r) : p ^ r / p = p ^ (r - 1) := by
  have h : p ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [h, Nat.mul_div_cancel_left _ (prime_pos p)]

/-- Shifting both coordinates by `k * p ^ (r-1)` shifts only the two top digits,
i.e. entries `0` and `r` of the location vector. -/
lemma locVec_shift_val (hr : 2 ≤ r) (i j k : ℕ) (t : Fin (2 * r)) :
    locVec (p := p) r ((i + k * p ^ (r - 1)) % p ^ r)
        ((j + k * p ^ (r - 1)) % p ^ r) t =
      locVec (p := p) r i j t + (if t.val = 0 ∨ t.val = r then (k : ZMod p) else 0) := by
  by_cases ht : t.val < r
  · have ha : r - 1 - t.val < r := by omega
    simp only [locVec, ht, if_true]
    rw [cast_div_mod_pow ha, div_add_shift ha i k]
    congr 1
    by_cases h0 : t.val = 0
    · rw [if_pos (by omega : r - 1 - t.val = r - 1),
        if_pos (by omega : t.val = 0 ∨ t.val = r)]
    · rw [if_neg (by omega : ¬ (r - 1 - t.val = r - 1)),
        if_neg (by omega : ¬ (t.val = 0 ∨ t.val = r))]
  · have ha : r - 1 - (t.val - r) < r := by omega
    simp only [locVec, ht, if_false]
    rw [cast_div_mod_pow ha, div_add_shift ha j k]
    congr 1
    by_cases hrt : t.val = r
    · rw [if_pos (by omega : r - 1 - (t.val - r) = r - 1),
        if_pos (by omega : t.val = 0 ∨ t.val = r)]
    · rw [if_neg (by omega : ¬ (r - 1 - (t.val - r) = r - 1)),
        if_neg (by omega : ¬ (t.val = 0 ∨ t.val = r))]

/-- Vector form of `locVec_shift_val`. -/
lemma locVec_shift (hr : 2 ≤ r) (i j k : ℕ) :
    locVec (p := p) r ((i + k * p ^ (r - 1)) % p ^ r)
        ((j + k * p ^ (r - 1)) % p ^ r) =
      locVec (p := p) r i j + (k : ZMod p) • wvec (p := p) r := by
  funext t
  rw [Pi.add_apply, Pi.smul_apply, locVec_shift_val hr i j k t]
  congr 1
  by_cases h : t.val = 0 ∨ t.val = r
  · rw [if_pos h]
    simp only [wvec, if_pos h, smul_eq_mul, mul_one]
  · rw [if_neg h]
    simp only [wvec, if_neg h, smul_eq_mul, mul_zero]

/-- The two unit vectors of the certificate add up to `wvec`. -/
lemma ite_add_ite_wvec (_hr : 2 ≤ r) (i : Fin (2 * r)) :
    ((if i.val = 0 then (1 : ZMod p) else 0) + (if i.val = r then 1 else 0)) =
      if i.val = 0 ∨ i.val = r then 1 else 0 := by
  by_cases h0 : i.val = 0
  · rw [if_pos h0, if_pos (by omega : i.val = 0 ∨ i.val = r),
      if_neg (by omega : ¬ i.val = r)]
    ring
  · by_cases hr' : i.val = r
    · rw [if_neg h0, if_pos hr', if_pos (by omega : i.val = 0 ∨ i.val = r)]
      ring
    · rw [if_neg h0, if_neg hr', if_neg (by omega : ¬ (i.val = 0 ∨ i.val = r))]
      ring

/-- `e_1 + e_{r+1}` is `wvec`. -/
lemma piSingle_add_eq_wvec (hr : 2 ≤ r) :
    (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) (1 : ZMod p) +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) (1 : ZMod p)) = wvec (p := p) r := by
  funext i
  have hR : ((Pi.single (⟨0, by omega⟩ : Fin (2 * r)) (1 : ZMod p) +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) (1 : ZMod p) : Fin (2 * r) → ZMod p)) i =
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
  rw [hR, ite_add_ite_wvec hr i]
  rfl

/-- The inverse matrix sends the certificate vector back to `δ`. -/
lemma mulVec_inv_wvec (hr : 2 ≤ r) :
    Matrix.mulVec (LorchM (p := p) r)⁻¹ (wvec (p := p) r) = delta (p := p) r := by
  have hdet : IsUnit (LorchM (p := p) r).det :=
    isUnit_iff_ne_zero.mpr (LorchM_det_ne_zero hr)
  have hMM : (LorchM (p := p) r)⁻¹ * (LorchM (p := p) r) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hcert : Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) = wvec (p := p) r := by
    rw [(lorchM_delta_certificate hr).1]
    exact piSingle_add_eq_wvec hr
  calc Matrix.mulVec (LorchM (p := p) r)⁻¹ (wvec (p := p) r)
      = Matrix.mulVec (LorchM (p := p) r)⁻¹
          (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r)) := by rw [hcert]
    _ = Matrix.mulVec ((LorchM (p := p) r)⁻¹ * (LorchM (p := p) r)) (delta (p := p) r) := by
          rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p)) (delta (p := p) r) := by
          rw [hMM]
    _ = delta (p := p) r := Matrix.one_mulVec _

/-- One term of the complementary diagonal is a point of the `δ`-orbit. -/
lemma linSq_diag_step (hr : 2 ≤ r) (i j k : ℕ) :
    linSq (p := p) r (LorchM (p := p) r) (cyc (n := p ^ r) (i + k * (p ^ r / p)))
        (cyc (n := p ^ r) (j + k * (p ^ r / p))) =
      symVal (2 * r) (fun t =>
        (Matrix.mulVec (LorchM (p := p) r)⁻¹ (locVec (p := p) r i j)) t +
          (k : ZMod p) * delta (p := p) r t) := by
  rw [pow_div_self (p := p) (by omega : 1 ≤ r)]
  simp only [linSq, cyc, Fin.val_mk]
  rw [locVec_shift hr i j k, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_inv_wvec hr]
  congr 1

/-- Lorch's Lemma 4.2 for the repaired definitions: the square of order `p ^ r`
built from the matrix `M` of §4 has the complementary property. -/
theorem linSq_hasComplementaryProperty_v3 (hr : 2 ≤ r) :
    HasComplementaryProperty p (linSq (p := p) r (LorchM (p := p) r)) := by
  intro i j
  have hsum : (∑ k ∈ Finset.range p, linSq (p := p) r (LorchM (p := p) r)
        (cyc (n := p ^ r) (i + k * (p ^ r / p)))
        (cyc (n := p ^ r) (j + k * (p ^ r / p)))) =
      ∑ k ∈ Finset.range p, symVal (2 * r) (fun t =>
        (Matrix.mulVec (LorchM (p := p) r)⁻¹ (locVec (p := p) r i j)) t +
          (k : ZMod p) * delta (p := p) r t) :=
    Finset.sum_congr rfl (fun k _ => linSq_diag_step hr i j k)
  rw [hsum]
  have horbit := sum_orbit_general_aux (p := p) (m := 2 * r)
    (fun t => (Matrix.mulVec (LorchM (p := p) r)⁻¹ (locVec (p := p) r i j)) t)
    (delta (p := p) r) (fun t => delta_ne_zero t)
  rw [horbit]
  have hpow : (p ^ r) ^ 2 = p ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow]

end TypeP
end MagicSquares

/-! ## The submitted target

`Theorems/Lemma_4_2_v3.lean` (source-corrected), reproduced verbatim as the target
statement; `solution` below has exactly its binder structure
`{p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)` and conclusion.
-/

open MagicSquares.TypeP

variable {p r : ℕ} [Fact p.Prime]

/-- Lorch's Lemma 4.2 for the corrected construction: for every prime `p` and every
`r ≥ 2`, the square `linSq r M` of order `p ^ r` built from the corrected matrix `M`
of `Definitions.Def_LorchLinear_v3` has the complementary property. -/
theorem solution (hr : 2 ≤ r) :
    HasComplementaryProperty p (linSq r (LorchM (p := p) r)) :=
  MagicSquares.TypeP.linSq_hasComplementaryProperty_v3 hr

#check @solution

/-- Literal restatement of the target declaration
`MagicSquares.TypeP.linSq_hasComplementaryProperty_v3` of
`Theorems/Lemma_4_2_v3.lean`, to certify the binder structure and conclusion of
`solution`. -/
theorem solution_restates_target : ∀ {p r : ℕ} [Fact p.Prime], 2 ≤ r →
    HasComplementaryProperty p (linSq r (LorchM (p := p) r)) := by
  intro p r _ hr
  exact solution hr

#print axioms solution
