-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.mulOneRealTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:05:47.023014+00:00
-- url     : https://prove2.me/submissions/08391435-bb5c-4cda-99c8-d2bc1cc10cd7

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 1 = a :=
  mul_one a
