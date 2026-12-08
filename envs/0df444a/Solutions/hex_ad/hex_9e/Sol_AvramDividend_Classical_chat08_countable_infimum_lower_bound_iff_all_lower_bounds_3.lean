-- Prove2me | solution 3 for AvramDividend.Classical.chat08_countable_infimum_lower_bound_iff_all_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:45.558789+00:00
-- url     : https://prove2.me/submissions/30048207-90ae-4935-afd5-cf11a4d76a66

import Mathlib.Probability.Process.Stopping

open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (t : WithTop ℝ≥0) (ω : Ω) :
    t ≤ (⨅ k : ℕ, τ k ω) ↔ ∀ k : ℕ, t ≤ τ k ω := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
