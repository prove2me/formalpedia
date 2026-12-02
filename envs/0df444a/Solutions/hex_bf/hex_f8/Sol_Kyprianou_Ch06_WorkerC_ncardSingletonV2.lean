-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ncardSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:58:07.082083+00:00
-- url     : https://prove2.me/submissions/0f64230e-7ed4-4f08-b80c-20b6276790d2

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Nat) : Set.ncard ({a} : Set Nat) = 1 := by
  exact Set.ncard_singleton a
