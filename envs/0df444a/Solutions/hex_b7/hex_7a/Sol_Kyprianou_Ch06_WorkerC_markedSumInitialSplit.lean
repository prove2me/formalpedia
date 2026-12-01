-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedSumInitialSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:33:38.936916+00:00
-- url     : https://prove2.me/submissions/1ef8a33a-c939-4718-80d2-88f2686b239d

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (n : Nat) :
    ∑ i ∈ Finset.range (n + 1), f i =
      f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring
