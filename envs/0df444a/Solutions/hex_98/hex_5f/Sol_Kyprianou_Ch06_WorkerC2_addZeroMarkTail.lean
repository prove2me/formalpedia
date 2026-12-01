-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.addZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:55:00.312138+00:00
-- url     : https://prove2.me/submissions/ad382d26-2d98-4377-9484-26116884fa53

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a + 0 = a :=
  add_zero a
