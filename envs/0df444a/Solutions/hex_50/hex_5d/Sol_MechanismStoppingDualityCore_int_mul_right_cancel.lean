-- Prove2me | solution 1 for MechanismStoppingDualityCore.int_mul_right_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:39.229185+00:00
-- url     : https://prove2.me/submissions/a965b2bb-bacd-408e-b3a7-c40756964baf

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hc) h
