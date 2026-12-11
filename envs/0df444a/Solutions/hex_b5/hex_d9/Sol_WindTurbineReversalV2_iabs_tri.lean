-- Prove2me | solution 1 for WindTurbineReversalV2.iabs_tri
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:04:21.770688+00:00
-- url     : https://prove2.me/submissions/80bfae70-2e3c-4e54-b827-fd86a0ed7bfa

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega
