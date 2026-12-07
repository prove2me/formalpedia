-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.mulOneRealTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.511574+00:00
-- url     : https://prove2.me/submissions/ab7ebaf4-8f52-445e-b5d0-463a9eadd08f

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 1 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
