-- Prove2me | solution 1 for exists_orth_decomp
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:12.233463+00:00
-- url     : https://prove2.me/submissions/7698efa9-ed4f-4466-9fe9-7d03344ce38e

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

theorem solution (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    ∃ x₀ ∈ K, ∃ x₁ ∈ Kᗮ, x = x₀ + x₁ := by
  exact ⟨K.starProjection x, K.starProjection_apply_mem x, x - K.starProjection x, K.sub_starProjection_mem_orthogonal x, by abel⟩
