-- Prove2me | solution 1 for finiteDimensional_ker_of_isCompactOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:03:35.816459+00:00
-- url     : https://prove2.me/submissions/854cef44-643a-4b43-b07b-8b57e739f8f4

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
omit [CompleteSpace E]
theorem _root_.solution {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {w : ℂ} (hw : w ≠ 1) :
    FiniteDimensional ℂ (LinearMap.ker ((U₀ - w • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
  set K₀ := LinearMap.ker ((U₀ - w • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) with hK₀
  have hμ : w - 1 ≠ 0 := sub_ne_zero.2 hw
  obtain ⟨S, hS, hCS⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := ((U₀ - 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)) hC 1
  have hclosed : IsClosed (K₀ : Set E) := ContinuousLinearMap.isClosed_ker _
  refine FiniteDimensional.of_isCompact_closedBall₀ ℂ one_pos ?_
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  refine IsCompact.of_isClosed_subset (hS.smul (w - 1)⁻¹)
    (hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closedBall) ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : U₀ k = w • (k : E) := by
    have h2 : (U₀ - w • 1) (k : E) = 0 := k.2
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_eq_zero] at h2
    exact h2
  refine ⟨(U₀ - 1) k, hCS ⟨k, ?_, rfl⟩, ?_⟩
  · simpa using hk
  · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hk1]
    rw [show w • (k : E) - k = (w - 1) • (k : E) by rw [sub_smul, one_smul], smul_smul,
      inv_mul_cancel₀ hμ, one_smul]
