-- Prove2me | solution 1 for WindTurbineReversalV2.ipos_le_of
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:04:22.418693+00:00
-- url     : https://prove2.me/submissions/93f92840-da15-41eb-8ba5-e2970dcfcaa6

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution {x b : Int} (h0 : 0 ≤ b) (hx : x ≤ b) : ipos x ≤ b := by
  dsimp only [ipos]; split <;> omega
