-- Prove2me | solution 2 for MechanismStoppingDualityCore.qMul_one_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:06:03.394361+00:00
-- url     : https://prove2.me/submissions/ad5c8698-9cd5-4cf7-91a5-71fbed2f7462

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qMul qOne a) a := by
  simp only [qEq, qMul, qOne, Int.natCast_mul]; grind
