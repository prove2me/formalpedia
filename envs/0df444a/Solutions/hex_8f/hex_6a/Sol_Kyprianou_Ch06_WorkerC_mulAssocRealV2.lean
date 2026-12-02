-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.mulAssocRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:48:06.897194+00:00
-- url     : https://prove2.me/submissions/f79d0827-5e27-485b-b349-50bf8d3d2c1e

import Mathlib
set_option autoImplicit false
theorem solution
    (a b c : Real) : (a * b) * c = a * (b * c) := by
  exact mul_assoc a b c
