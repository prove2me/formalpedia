-- Prove2me | solution 1 for Young.Hybrid.exists_bound_iteratedFDeriv_of_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:50.266906+00:00
-- url     : https://prove2.me/submissions/41e1cbef-6a83-46af-83d7-750c618b9534

import Mathlib

/-!
# Compatibility lemmas for the Prove2Me port

Two lemmas from a newer Mathlib than the one on Prove2Me (0df444a), proved here so that the
formalisation builds against the platform's Mathlib.
-/

open scoped FourierTransform ContDiff
open MeasureTheory

namespace Young.Hybrid





end Young.Hybrid



open scoped FourierTransform ContDiff
open MeasureTheory

/-- A smooth compactly supported function has uniformly bounded derivatives up to order `N`. -/
theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hb : ∀ i : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := fun i ↦
    (hf.iteratedFDeriv i).exists_bound_of_continuous
      (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (N + 1), |C i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun i hi x ↦ ?_⟩
  exact (hC i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega))))
