-- Prove2me | solution 1 for compress_isSelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:06.788588+00:00
-- url     : https://prove2.me/submissions/190000d4-2681-4aef-a280-d46c903f654b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_61.hex_76.Thm_inner_compress

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]
theorem _root_.solution {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (compress K A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro y z
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_conj_symm, inner_compress, inner_compress, ← inner_conj_symm (z : E)]
  have := hA (y : E) (z : E)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this]
  exact Complex.conj_conj _
