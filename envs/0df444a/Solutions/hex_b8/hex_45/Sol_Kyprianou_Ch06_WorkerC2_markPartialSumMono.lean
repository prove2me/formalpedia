-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markPartialSumMono
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:22:10.866717+00:00
-- url     : https://prove2.me/submissions/631fe114-d68e-4134-ac2e-70b72e7ae7f8

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) (n : Nat)
    (hM : ∀ i, 0 ≤ M i) :
    ∑ i ∈ Finset.range n, M i ≤ ∑ i ∈ Finset.range (n + 1), M i := by
  rw [Finset.sum_range_succ]
  linarith [hM n]
