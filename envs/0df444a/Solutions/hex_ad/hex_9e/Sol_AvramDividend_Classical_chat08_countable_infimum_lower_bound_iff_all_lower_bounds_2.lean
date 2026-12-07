-- Prove2me | solution 2 for AvramDividend.Classical.chat08_countable_infimum_lower_bound_iff_all_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:02.990789+00:00
-- url     : https://prove2.me/submissions/11da46ad-009a-45ee-9904-2147696d2219

import Mathlib.Probability.Process.Stopping

open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (t : WithTop ℝ≥0) (ω : Ω) :
    t ≤ (⨅ k : ℕ, τ k ω) ↔ ∀ k : ℕ, t ≤ τ k ω := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
