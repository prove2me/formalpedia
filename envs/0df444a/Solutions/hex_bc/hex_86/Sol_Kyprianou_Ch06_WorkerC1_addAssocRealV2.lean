-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addAssocRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:47:52.589901+00:00
-- url     : https://prove2.me/submissions/12697004-afd1-4310-84e0-66bbdcedce01

import Mathlib
set_option autoImplicit false
theorem solution
    (a b c : Real) : (a + b) + c = a + (b + c) := by
  exact add_assoc a b c
