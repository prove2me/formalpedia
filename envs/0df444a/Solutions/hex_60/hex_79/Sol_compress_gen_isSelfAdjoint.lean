-- Prove2me | solution 1 for compress_gen_isSelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:27:10.297987+00:00
-- url     : https://prove2.me/submissions/afb4785d-f6b4-4f0c-9dc6-e329991a08d0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (π ∘L A ∘L ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_conj_symm, inner_compress_gen hadj, inner_compress_gen hadj, ← inner_conj_symm (ι x)]
  have := hA (ι y) (ι x)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this]
