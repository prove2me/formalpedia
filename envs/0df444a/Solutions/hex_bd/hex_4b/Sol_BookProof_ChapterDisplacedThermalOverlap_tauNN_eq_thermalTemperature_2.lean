-- Prove2me | solution 2 for BookProof.ChapterDisplacedThermalOverlap.tauNN_eq_thermalTemperature
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:51:38.178885+00:00
-- url     : https://prove2.me/submissions/574071b3-129a-4628-9908-8f68df310ab6

-- Generated from ChapterDisplacedThermalOverlap.lean — theorem BookProof.ChapterDisplacedThermalOverlap.tauNN_eq_thermalTemperature
import Mathlib
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterDisplacedThermalOverlap


noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
theorem solution (nbar : ℝ≥0) :
    ((tauNN nbar : ℝ≥0) : ℝ)
      = BookProof.ChapterCoherentTemperature.thermalTemperature (nbar : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
