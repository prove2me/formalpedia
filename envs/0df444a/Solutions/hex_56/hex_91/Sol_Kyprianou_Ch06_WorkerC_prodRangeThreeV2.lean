-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.prodRangeThreeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:20:47.231059+00:00
-- url     : https://prove2.me/submissions/7f64a03d-81b2-4d1f-b276-323d5ecd2547

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∏ i ∈ Finset.range 3, f i = f 0 * f 1 * f 2 := by
  have h3 : (3 : Nat) = 2 + 1 := by
    norm_num
  conv_lhs => rw [h3]
  rw [Finset.prod_range_succ]
  have h2 : ∏ i ∈ Finset.range 2, f i = f 0 * f 1 := by
    have h2a : (2 : Nat) = 1 + 1 := by norm_num
    conv_lhs => rw [h2a]
    rw [Finset.prod_range_succ]
    simp
  rw [h2]
