-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.geometricOccupancy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:11:26.231987+00:00
-- url     : https://prove2.me/submissions/93f8a49f-7fa5-4604-9928-5ef001659dfb

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.geometricOccupancy_nonneg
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
theorem solution (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    0 ≤ geometricOccupancy r n := mul_nonneg (by linarith) (pow_nonneg h0 n)
