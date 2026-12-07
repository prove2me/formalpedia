-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.expZeroEqOneDiscount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:10.163488+00:00
-- url     : https://prove2.me/submissions/f304505a-a5d3-4b36-97ed-843e9b437904

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution : Real.exp 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
