-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:06:42.950058+00:00
-- url     : https://prove2.me/submissions/b9a869a2-bcc3-45a1-aec1-f739f566425d

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b c : RatQ) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  simp only [qEq, qMul, qAdd, Int.natCast_mul]; grind
