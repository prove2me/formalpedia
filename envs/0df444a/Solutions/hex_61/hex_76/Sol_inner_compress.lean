-- Prove2me | solution 1 for inner_compress
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:27:10.834825+00:00
-- url     : https://prove2.me/submissions/dab7769f-f677-4f22-86da-a58db28aaf2d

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

theorem solution (A : E →L[ℂ] E) (y z : K) :
    ⟪y, compress K A z⟫_ℂ = ⟪(y : E), A z⟫_ℂ := by
  simp only [compress, ContinuousLinearMap.comp_apply]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y (A (K.subtypeL z))
