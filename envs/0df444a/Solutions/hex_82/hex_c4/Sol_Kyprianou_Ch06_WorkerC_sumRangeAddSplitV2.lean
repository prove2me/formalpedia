-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeAddSplitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:24:30.553742+00:00
-- url     : https://prove2.me/submissions/6ec33855-58a5-4ea0-af0a-14b92724f7ca

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (m n : Nat) : ∑ i ∈ Finset.range (m + n), f i =
    (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m + i) := by
  have h := Finset.sum_range_add f m n
  rw [h]
