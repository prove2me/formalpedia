-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_one_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:40.979946+00:00
-- url     : https://prove2.me/submissions/3110fc04-dc88-47b8-befb-22e0d5de41b5

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qMul qOne a) a := by
  simp [qEq, qMul, qOne]
