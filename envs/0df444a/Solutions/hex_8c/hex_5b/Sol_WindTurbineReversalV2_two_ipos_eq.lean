-- Prove2me | solution 1 for WindTurbineReversalV2.two_ipos_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:04:33.920531+00:00
-- url     : https://prove2.me/submissions/5f2e52ef-49a1-47b4-8c11-1ebd37138b31

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : 2 * ipos x = x + iabs x := by
  unfold ipos iabs; split <;> omega
