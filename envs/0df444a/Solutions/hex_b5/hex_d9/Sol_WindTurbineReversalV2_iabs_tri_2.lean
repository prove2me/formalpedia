-- Prove2me | solution 2 for WindTurbineReversalV2.iabs_tri
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:04:45.805651+00:00
-- url     : https://prove2.me/submissions/989cf5ba-fccb-49af-99db-3b9c89785054

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  dsimp only [iabs]; split <;> split <;> split <;> omega
