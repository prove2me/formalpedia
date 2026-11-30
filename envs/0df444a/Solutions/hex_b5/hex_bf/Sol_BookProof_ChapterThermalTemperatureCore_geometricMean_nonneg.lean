-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.geometricMean_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:11:27.49655+00:00
-- url     : https://prove2.me/submissions/3bb20f5c-3e90-4087-ac42-6865ff17aecb

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.geometricMean_nonneg
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
open BookProof.ChapterThermalTemperatureCore



noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (h0 : 0 ≤ r) (h1 : r < 1) : 0 ≤ geometricMean r := div_nonneg h0 (by linarith)
