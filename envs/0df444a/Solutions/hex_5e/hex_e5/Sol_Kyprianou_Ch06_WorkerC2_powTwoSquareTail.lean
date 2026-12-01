-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.powTwoSquareTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:26:44.384843+00:00
-- url     : https://prove2.me/submissions/cc6cc01b-91bf-4532-a679-40b5e107f123

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 2 = a * a :=
  pow_two a
