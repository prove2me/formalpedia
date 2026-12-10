-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.modified_params
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:17:53.707583+00:00
-- url     : https://prove2.me/submissions/548fa7b1-cc3e-4719-b916-048e6c120589

import Mathlib
theorem solution (p q : ℕ) (hq : 1 ≤ q) (h : 2 * p ≤ q) :
    p ≤ q - p + 1 ∧ 2 ≤ q - p + 1 ∧
      ((p : ℚ) / ((q - p + 1 : ℕ) - 1 + p : ℚ)) = (p : ℚ) / q := by
  refine ⟨by omega, by omega, ?_⟩
  have : (((q - p + 1 : ℕ) : ℚ) - 1 + p) = q := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
