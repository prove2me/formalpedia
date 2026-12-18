-- Prove2me | solution 1 for PriorAgnosticAgg.half_sum_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:36:31.862158+00:00
-- url     : https://prove2.me/submissions/58c56ea6-4c35-4852-a500-c264eeb7479b

import Mathlib

namespace PriorAgnosticAgg

/-- The elementary inequality used in the proof of Theorem 5.1 (arXiv:2604.24517v2, p. 22): for all
real `a, b, c`, `½((c−a)² + (c−b)²) = (c − (a+b)/2)² + (a−b)²/4 ≥ (a−b)²/4`. -/
theorem half_sum_sq_identity (a b c : ℝ) :
    (1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) = (c - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 4) ∧
    (a - b) ^ 2 / 4 ≤ 1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) := by
  have h : 1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) = (c - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 4 := by ring
  exact ⟨h, by rw [h]; nlinarith [sq_nonneg (c - (a + b) / 2)]⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (a b c : ℝ) :
    (1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) = (c - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 4) ∧
    (a - b) ^ 2 / 4 ≤ 1 / 2 * ((c - a) ^ 2 + (c - b) ^ 2) :=
  half_sum_sq_identity a b c
