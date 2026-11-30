-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:33:52.725748+00:00
-- url     : https://prove2.me/submissions/a2b1436a-6c47-46c7-979c-173c5785db5a

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Theorems.hex_b5.hex_bf.Thm_BookProof_ChapterThermalTemperatureCore_geometricMean_nonneg
import Theorems.hex_9b.hex_36.Thm_BookProof_ChapterThermalTemperatureCore_geometricOccupancy_eq_thermalProb
import Theorems.hex_7a.hex_a3.Thm_BookProof_ChapterCoherentTemperature_thermalProb_variance
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore



noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (h0 : 0 ≤ r) (h1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * geometricOccupancy r n)
      - (∑' n : ℕ, (n : ℝ) * geometricOccupancy r n) ^ 2 = r / (1 - r) ^ 2 := by

  have h1' : (0 : ℝ) < 1 - r := by linarith
  have hc2 : ∀ n : ℕ, (n : ℝ) ^ 2 * geometricOccupancy r n
      = (n : ℝ) ^ 2 * thermalProb (geometricMean r) n := fun n => by
    rw [geometricOccupancy_eq_thermalProb h0 h1]
  have hc1 : ∀ n : ℕ, (n : ℝ) * geometricOccupancy r n
      = (n : ℝ) * thermalProb (geometricMean r) n := fun n => by
    rw [geometricOccupancy_eq_thermalProb h0 h1]
  rw [tsum_congr hc2, tsum_congr hc1,
    thermalProb_variance (geometricMean_nonneg h0 h1), geometricMean]
  field_simp
  ring
