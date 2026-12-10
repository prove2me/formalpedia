-- Prove2me | solution 1 for StrassenSpectrumObstruction.mul_reassoc4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:41:14.659097+00:00
-- url     : https://prove2.me/submissions/78ce0516-c34a-4284-95cb-6253e3d8386e

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]
