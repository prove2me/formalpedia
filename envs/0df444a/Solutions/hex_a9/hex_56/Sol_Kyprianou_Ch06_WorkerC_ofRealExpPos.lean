-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ofRealExpPos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:41:44.5901+00:00
-- url     : https://prove2.me/submissions/9733a92a-463f-4159-9e5d-f264696cd4e3

import Mathlib
set_option autoImplicit false
theorem solution
    (x : Real) : 0 < ENNReal.ofReal (Real.exp x) := by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos x)
