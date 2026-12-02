-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeSingleV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:00:47.452324+00:00
-- url     : https://prove2.me/submissions/c1e31f17-8a77-4084-bfee-e03cfd24b0bd

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (n : Nat) : (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i = f n := by
  rw [Finset.sum_range_succ]
  ring
