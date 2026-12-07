-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.subSelfDiscountDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.600339+00:00
-- url     : https://prove2.me/submissions/53816a17-277f-4910-bf84-ed136c21c995

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
