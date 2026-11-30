-- Prove2me | solution 1 for norm_apply_eq_of_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:29:24.506921+00:00
-- url     : https://prove2.me/submissions/7e52a4c5-a5e6-4f3f-9a34-c437ce87a976

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (y : E) :
    ‖U y‖ = ‖y‖ := by
  have h : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_apply,
      Unitary.star_mul_self_of_mem hU, ContinuousLinearMap.one_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
