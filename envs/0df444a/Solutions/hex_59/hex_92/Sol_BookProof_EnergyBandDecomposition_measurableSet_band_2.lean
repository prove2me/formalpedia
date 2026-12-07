-- Prove2me | solution 2 for BookProof.EnergyBandDecomposition.measurableSet_band
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:55.595164+00:00
-- url     : https://prove2.me/submissions/4afc2add-3a69-48bd-85cb-cb403ea7f6fd

-- Generated from ChapterEnergyBandDecomposition.lean — theorem BookProof.EnergyBandDecomposition.measurableSet_band
import Mathlib
import Definitions.hex_7b.hex_16.Def_ChapterEnergyBandDecomposition
open BookProof.EnergyBandDecomposition



open MeasureTheory

variable {X : Type*} {E : X → ℝ} {ε : ℝ} {k : ℤ} {x : X}
theorem solution [MeasurableSpace X] (hE : Measurable E) (ε : ℝ) (k : ℤ) :
    MeasurableSet (band E ε k) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
