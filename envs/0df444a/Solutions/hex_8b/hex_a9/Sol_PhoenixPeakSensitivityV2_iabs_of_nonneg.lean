-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.iabs_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:44:40.761707+00:00
-- url     : https://prove2.me/submissions/ad1f0991-98a6-4621-b5f6-620b56c43fdb

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution {x : Int} (hx : 0 ≤ x) : iabs x = x := by
  dsimp only [iabs]; split <;> omega
