-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.expPosRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:54:33.930343+00:00
-- url     : https://prove2.me/submissions/9bf2099d-3709-4793-98e7-ad97672764a2

import Mathlib
set_option autoImplicit false
theorem solution
    (x : Real) : 0 < Real.exp x := by
  exact Real.exp_pos x
