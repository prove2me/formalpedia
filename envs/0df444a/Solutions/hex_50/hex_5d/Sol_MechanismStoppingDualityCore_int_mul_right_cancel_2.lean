-- Prove2me | solution 2 for MechanismStoppingDualityCore.int_mul_right_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:04:50.437865+00:00
-- url     : https://prove2.me/submissions/489bdc48-d416-43ab-98ae-a0cc8d83fdc5

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with hxy | hc0
  · omega
  · omega
