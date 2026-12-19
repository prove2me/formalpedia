-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.collision_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:10.338413+00:00
-- url     : https://prove2.me/submissions/f867084a-17a5-496b-8210-a2fdd5865e56

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision

noncomputable section

section
/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/

open scoped BigOperators RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]

omit [Fintype Z] in
private theorem sum_hashCoefficient_mul [Nonempty K] (h : Z → K) (z z' : Z) :
    ∑ k, hashCoefficient h z k * hashCoefficient h z' k =
      (if h z = h z' then 1 else 0) - (Fintype.card K : ℝ)⁻¹ := by
  classical
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi (u v : K) : (∑ k : K, (if u = k then (1 : ℝ) else 0) *
      (if v = k then 1 else 0)) = if u = v then 1 else 0 := by
    simp
  have hsum (u : K) : (∑ k : K, if u = k then (1 : ℝ) else 0) = 1 := by simp
  simp only [hashCoefficient, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hi]
  simp only [hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The collision coefficient is exact before applying its sign bound. -/
private theorem sum_sq_hashDeviation [Nonempty K] (h : Z → K) (x : Z → V) :
    ∑ k, ‖hashDeviation h x k‖ ^ 2 =
      ∑ z, ∑ z', ((if h z = h z' then 1 else 0) -
        (Fintype.card K : ℝ)⁻¹) * ⟪x z, x z'⟫ := by
  calc
    _ = ∑ k, ∑ z, ∑ z', (hashCoefficient h z k * hashCoefficient h z' k) *
        ⟪x z, x z'⟫ := by
      simp only [hashDeviation, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, mul_assoc]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro z' _
      rw [real_inner_comm (x z') (x z)]
    _ = ∑ z, ∑ z', (∑ k, hashCoefficient h z k * hashCoefficient h z' k) *
        ⟪x z, x z'⟫ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [sum_hashCoefficient_mul]
end CVQKD.Parallel.Extraction
end

/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/
open scoped BigOperators RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem solution [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (x : Z → V)
    (hx : ∀ z z', 0 ≤ ⟪x z, x z'⟫) :
    (∑ f, p f * ∑ k, ‖hashDeviation (h f) x k‖ ^ 2) ≤ ∑ z, ‖x z‖ ^ 2 := by
  classical
  have he : (∑ f, p f * ∑ k, ‖hashDeviation (h f) x k‖ ^ 2) =
      ∑ z, ∑ z', ((∑ f, p f * if h f z = h f z' then 1 else 0) -
        (Fintype.card K : ℝ)⁻¹) * ⟪x z, x z'⟫ := by
    simp only [sum_sq_hashDeviation, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z' _
    simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hp.2,
      one_mul]
  rw [he]
  apply Finset.sum_le_sum
  intro z _
  calc
    _ ≤ ∑ z', if z' = z then ‖x z‖ ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro z' _
      by_cases hzz : z' = z
      · subst z'
        simp only [if_true, mul_one, hp.2, real_inner_self_eq_norm_sq]
        have hm := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card K)))
          (sq_nonneg ‖x z‖)
        nlinarith
      · rw [if_neg hzz]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hh z z' (Ne.symm hzz))) (hx z z')
    _ = _ := by simp
