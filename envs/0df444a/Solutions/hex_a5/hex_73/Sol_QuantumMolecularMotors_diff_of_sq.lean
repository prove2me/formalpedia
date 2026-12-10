-- Prove2me | solution 1 for QuantumMolecularMotors.diff_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:11:06.166743+00:00
-- url     : https://prove2.me/submissions/462c6cf6-3022-45fd-8980-a75bfdfaf7a7

import Mathlib

theorem solution (x y : Int) :
    (x - y) * (x + y) = x * x - y * y := by
  ring
