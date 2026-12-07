-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.addNegCancelTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:17.052074+00:00
-- url     : https://prove2.me/submissions/cd53af91-ac54-4ded-a950-5cf920e9cc7a

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a + -a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
