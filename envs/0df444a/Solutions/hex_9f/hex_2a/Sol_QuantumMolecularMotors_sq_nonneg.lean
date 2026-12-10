-- Prove2me | solution 1 for QuantumMolecularMotors.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:11:09.308055+00:00
-- url     : https://prove2.me/submissions/abf29bb6-4cf4-41c4-a39a-e01aebd74667

import Mathlib

theorem solution (x : Int) : 0 ≤ x * x := by
  exact mul_self_nonneg x
