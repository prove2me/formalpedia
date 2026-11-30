-- Prove2me | solution 2 for inner_compress
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:39.5984+00:00
-- url     : https://prove2.me/submissions/00925b2d-18b9-48d6-b220-03266beb7889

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
variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]
theorem _root_.solution (A : E →L[ℂ] E) (y z : K) :
    ⟪y, compress K A z⟫_ℂ = ⟪(y : E), A z⟫_ℂ := by
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, Submodule.adjoint_orthogonalProjection,
    Submodule.subtypeL_apply]
