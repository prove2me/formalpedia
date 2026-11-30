-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_spatialCount_dirac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:27:39.983133+00:00
-- url     : https://prove2.me/submissions/a26eba45-cda8-4506-891c-a2b3c0d3ec3e

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_40.hex_82.Thm_FD1D_V5_ContinuousProcess_toMeasure_dirac
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution (L : ℕ) (s₀ : SpatialState m) :
    Measure.map (spatialCount L) (Measure.dirac s₀) =
      (FiniteLaw.dirac (spatialCount L s₀)).toMeasure := by
  rw [Measure.map_dirac' (spatialCount_measurable L)]
  exact (toMeasure_dirac (spatialCount L s₀)).symm
end FD1D.V5.ContinuousProcess
