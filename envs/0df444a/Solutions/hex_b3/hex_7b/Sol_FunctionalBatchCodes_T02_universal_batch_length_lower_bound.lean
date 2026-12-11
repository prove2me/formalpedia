-- Prove2me | solution 1 for FunctionalBatchCodes.T02_universal_batch_length_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:12:37.536226+00:00
-- url     : https://prove2.me/submissions/7c65393e-8b1e-4926-ac4d-929f9cc3a77c

import Mathlib.Tactic.Linarith

theorem solution (n nL N t : Nat)
    (havg : nL * N ≤ n) (hline : 2 * t ≤ n + nL) :
    2 * t * N ≤ n * (N + 1) := by
  have := Nat.mul_le_mul_right N hline
  nlinarith
