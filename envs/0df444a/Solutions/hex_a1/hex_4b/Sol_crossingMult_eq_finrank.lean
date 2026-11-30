-- Prove2me | solution 1 for crossingMult_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:21:28.878553+00:00
-- url     : https://prove2.me/submissions/17b07038-8376-4264-b752-f80f146d2d14

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U : ℝ → E →L[ℂ] E} {α t : ℝ}
    [FiniteDimensional ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))] :
    crossingMult U α t = (finrank ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)) : ℕ∞) := by
  unfold crossingMult
  rw [← Module.finrank_eq_rank]
  simp
