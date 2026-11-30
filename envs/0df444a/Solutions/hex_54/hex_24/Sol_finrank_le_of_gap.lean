-- Prove2me | solution 1 for finrank_le_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:42.988179+00:00
-- url     : https://prove2.me/submissions/6bab13c0-651e-4557-bb80-c2d8c3fbcb4b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U₀ : E →L[ℂ] E} {w : ℂ} (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀]
    {g : ℝ} (hgap : ∀ x ∈ K₀ᗮ, g * ‖x‖ ≤ ‖(U₀ - w • 1) x‖) (Z : Submodule ℂ E)
    [FiniteDimensional ℂ Z] (hZ : ∀ z ∈ Z, z ≠ 0 → ‖(U₀ - w • 1) z‖ < g * ‖z‖) :
    finrank ℂ Z ≤ finrank ℂ K₀ := by
  let f : Z →ₗ[ℂ] K₀ := (K₀.orthogonalProjection : E →ₗ[ℂ] K₀).comp Z.subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hzK : (z : E) ∈ K₀ᗮ := by
    rw [← Submodule.orthogonalProjection_eq_zero_iff]
    exact hz
  by_contra hz0
  have hz0' : (z : E) ≠ 0 := fun h => hz0 (Subtype.ext h)
  have h1 := hgap z hzK
  have h2 := hZ z z.2 hz0'
  linarith
