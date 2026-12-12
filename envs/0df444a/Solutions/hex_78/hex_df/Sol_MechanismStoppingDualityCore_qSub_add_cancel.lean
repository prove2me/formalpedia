-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSub_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:08:12.557214+00:00
-- url     : https://prove2.me/submissions/34cb1738-9f20-45f8-9a40-4b2952519bf3

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b : RatQ) : qEq (qAdd (qSub a b) b) a := by
  simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]; grind
