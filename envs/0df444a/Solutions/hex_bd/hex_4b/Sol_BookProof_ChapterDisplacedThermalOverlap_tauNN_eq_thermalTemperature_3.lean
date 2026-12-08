-- Prove2me | solution 3 for BookProof.ChapterDisplacedThermalOverlap.tauNN_eq_thermalTemperature
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:50.735469+00:00
-- url     : https://prove2.me/submissions/3fceacee-05a7-4f4d-bbdc-4abb3c07f8bc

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
