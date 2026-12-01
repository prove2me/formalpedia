-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.expNegInvRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:27:19.771516+00:00
-- url     : https://prove2.me/submissions/0608c954-e2a7-420b-9ffd-710f1f84be45

import Mathlib
set_option autoImplicit false
theorem solution
    (x : Real) : Real.exp (-x) = 1 / Real.exp x := by
  rw [Real.exp_neg, one_div]
