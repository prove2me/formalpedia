-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.iabs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:43:56.613566+00:00
-- url     : https://prove2.me/submissions/ff34c9ac-027f-48b3-bb5d-255984d6f98c

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (x : Int) : 0 ≤ iabs x := by
  dsimp only [iabs]; split <;> omega
