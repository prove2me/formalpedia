-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.iabs_tri
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:44:24.32506+00:00
-- url     : https://prove2.me/submissions/616e67f6-0106-438a-8011-8b856c190d29

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  dsimp only [iabs]; split <;> split <;> split <;> omega
