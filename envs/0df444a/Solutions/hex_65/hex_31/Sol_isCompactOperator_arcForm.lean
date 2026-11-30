-- Prove2me | solution 1 for isCompactOperator_arcForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:37.436468+00:00
-- url     : https://prove2.me/submissions/72e7439d-b038-4886-885f-2f743a5fe841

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
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U - 1 : E →L[ℂ] E) : E → E)) (c : ℝ) :
    IsCompactOperator (arcForm U c : E → E) := by
  have hS : IsCompactOperator ((star U - 1 : E →L[ℂ] E) : E → E) := by
    have h : (star U - 1 : E →L[ℂ] E) = -(star U * (U - 1)) := by
      rw [mul_sub, Unitary.star_mul_self_of_mem hU, mul_one]; abel
    rw [h]
    simpa [ContinuousLinearMap.coe_comp] using (hC.clm_comp (star U)).neg
  have h1 : ((2 : ℂ) • 1 - U - star U : E →L[ℂ] E) = -(U - 1) - (star U - 1) := by
    rw [two_smul]; abel
  have h2 : (U - star U : E →L[ℂ] E) = (U - 1) - (star U - 1) := by abel
  unfold arcForm
  rw [h1, h2]
  simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_neg']
  exact ((hC.neg.sub hS).smul _).add ((hC.sub hS).smul _)
