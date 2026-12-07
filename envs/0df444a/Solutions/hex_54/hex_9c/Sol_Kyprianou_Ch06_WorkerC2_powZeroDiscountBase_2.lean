-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.powZeroDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.020613+00:00
-- url     : https://prove2.me/submissions/4916e244-5051-49f2-b104-a55ad1b67973

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
