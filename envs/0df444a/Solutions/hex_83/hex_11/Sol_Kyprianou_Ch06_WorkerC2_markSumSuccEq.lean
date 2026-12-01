-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markSumSuccEq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:19:22.058823+00:00
-- url     : https://prove2.me/submissions/dfacea48-dc08-478a-b30f-392e43cd5798

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) (n : Nat) :
    ∑ i ∈ Finset.range (n + 1), M i =
    (∑ i ∈ Finset.range n, M i) + M n := by
  rw [Finset.sum_range_succ]
