-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.discountProdRangeZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:46:10.010185+00:00
-- url     : https://prove2.me/submissions/7e79af6b-fd9c-4263-8a54-59bc42992ccc

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) : ∏ i ∈ Finset.range 0, f i = 1 := by
  simp
