-- Prove2me | solution 2 for WindTurbineReversalV2.iabs_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:05:02.851878+00:00
-- url     : https://prove2.me/submissions/a0c84f13-0ed2-49dd-a331-398e1290cd1c

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : iabs x * iabs x = x * x := by
  dsimp only [iabs]; split <;> grind
