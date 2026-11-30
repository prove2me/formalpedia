-- Prove2me | solution 1 for one_le_crossingMult
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:47.050414+00:00
-- url     : https://prove2.me/submissions/79865e82-9ddd-4f3a-8819-24c97d73b846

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
theorem _root_.solution {U : ℝ → E →L[ℂ] E} {α t : ℝ} {x : E} (hx : x ≠ 0)
    (hUx : U t x = exp (α * I) • x) : 1 ≤ crossingMult U α t := by
  unfold crossingMult
  set K := LinearMap.ker ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hxK : x ∈ K := by
    simp [K, hUx]
  have h1 : (1 : Cardinal) ≤ Module.rank ℂ K := by
    have hKrank := Submodule.rank_mono (R := ℂ)
      ((Submodule.span_singleton_le_iff_mem x K).2 hxK)
    rw [← Module.finrank_eq_rank, finrank_span_singleton hx, Nat.cast_one] at hKrank
    simpa [K] using hKrank
  have := Cardinal.toENat.monotone' h1
  simpa [K] using this
