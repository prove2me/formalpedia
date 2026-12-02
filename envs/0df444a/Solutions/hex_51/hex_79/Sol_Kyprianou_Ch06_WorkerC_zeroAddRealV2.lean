-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.zeroAddRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:50:21.501881+00:00
-- url     : https://prove2.me/submissions/5515bb43-a521-4e06-b704-2db09ce8ad02

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 0 + a = a := by
  exact zero_add a
