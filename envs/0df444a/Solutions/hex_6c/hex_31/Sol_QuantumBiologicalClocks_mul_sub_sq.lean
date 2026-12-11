-- Prove2me | solution 1 for QuantumBiologicalClocks.mul_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:08:07.136178+00:00
-- url     : https://prove2.me/submissions/a2dad0ba-7ca0-47f4-a376-fd57221eadfa

import Mathlib.Tactic.Ring
theorem solution (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by ring
