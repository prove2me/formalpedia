-- Prove2me | solution 2 for WindTurbineReversalV2.two_ipos_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:04:33.972026+00:00
-- url     : https://prove2.me/submissions/fdab4264-0534-4ee5-a2b7-071988baf0cc

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : 2 * ipos x = x + iabs x := by
  dsimp only [ipos, iabs]; split <;> omega
