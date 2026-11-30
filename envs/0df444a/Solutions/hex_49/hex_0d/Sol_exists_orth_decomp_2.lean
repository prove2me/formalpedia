-- Prove2me | solution 2 for exists_orth_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:50.605437+00:00
-- url     : https://prove2.me/submissions/ef2ad86c-da40-4ced-96bd-ade8effc8b63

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
theorem _root_.solution (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    ∃ x₀ ∈ K, ∃ x₁ ∈ Kᗮ, x = x₀ + x₁ :=
  ⟨K.starProjection x, K.starProjection_apply_mem x, x - K.starProjection x,
    K.sub_starProjection_mem_orthogonal x, by abel⟩
