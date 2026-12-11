-- Prove2me | solution 1 for QuantumEcology.T36_planar_configuration_zero_volume
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:19:57.781201+00:00
-- url     : https://prove2.me/submissions/4d898045-da5e-41f3-a4de-3681088c7aaa

import Mathlib.Tactic

theorem solution (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    (0 : Int) * x1 + 0 * y1 + 0 * x2 + 0 * y2 + 0 * x3 + 0 * y3 + 0 * x4 + 0 * y4 = 0 := by simp
