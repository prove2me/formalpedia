-- Prove2me | solution 2 for norm_le_one_of_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:41.811906+00:00
-- url     : https://prove2.me/submissions/479c3311-91ba-4430-8d5c-57094dd75d03

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {W : E →L[ℂ] E} (hW : W ∈ unitary (E →L[ℂ] E)) : ‖W‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖W x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ⟪W x, W x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.mul_apply, Unitary.star_mul_self_of_mem hW,
        ContinuousLinearMap.one_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  rw [one_mul]
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).le
