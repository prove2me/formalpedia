-- Prove2me | solution 1 for KDistinctLB.claim_3_10
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:02.658731+00:00
-- url     : https://prove2.me/submissions/0eb76d18-744a-405b-b64e-8156168b68c6

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical KDistinctLB

private theorem norm_sq_slices {ι α : Type*} [Fintype ι] [Fintype α]
    (v : EuclideanSpace ℂ (ι × α)) :
    ‖v‖ ^ 2 = ∑ a, ∑ i, ‖v (i, a)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]

private theorem liftA_apply_slice {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (K : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι × α)) (i : ι) (a : α) :
    app (liftA K) v (i, a) = app K (WithLp.toLp 2 fun j => v (j, a)) i := by
  simp [app, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftA,
    Matrix.one_apply, mul_ite, ite_mul]

theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R) (γ : ℝ)
    (hγ : 0 ≤ γ) (ψ : EuclideanSpace ℂ (I × Reg n q W)) (hψ : P.IsStronglyAC γ ψ) :
    P.IsACA γ ψ := by
  obtain ⟨H, hH, hmem⟩ := hψ
  intro ρ
  apply le_of_sq_le_sq _ (mul_nonneg hγ (norm_nonneg _))
  rw [mul_pow, norm_sq_slices, norm_sq_slices, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hH _ (hmem a) ρ) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simp only [liftA_apply_slice]
  exact h
