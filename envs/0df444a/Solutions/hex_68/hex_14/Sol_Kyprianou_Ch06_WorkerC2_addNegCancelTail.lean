-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.addNegCancelTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:24:39.685887+00:00
-- url     : https://prove2.me/submissions/7191b291-4f03-4310-bc0c-fb0d1ea784f4

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a + -a = 0 :=
  add_neg_cancel a
