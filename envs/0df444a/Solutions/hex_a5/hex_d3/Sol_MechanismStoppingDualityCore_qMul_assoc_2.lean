-- Prove2me | solution 2 for MechanismStoppingDualityCore.qMul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:05:51.98676+00:00
-- url     : https://prove2.me/submissions/25eaeb6b-c5aa-40bf-86c2-63efa8cf8234

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  simp only [qEq, qMul, Int.natCast_mul]; grind
