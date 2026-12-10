-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.iabs_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:44:07.8349+00:00
-- url     : https://prove2.me/submissions/e57807ea-2e68-41f9-9a28-ca6d228ca25e

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (x b : Int) : iabs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  dsimp only [iabs]; split <;> omega
