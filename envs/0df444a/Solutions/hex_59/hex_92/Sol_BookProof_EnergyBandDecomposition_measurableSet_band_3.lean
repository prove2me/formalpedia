-- Prove2me | solution 3 for BookProof.EnergyBandDecomposition.measurableSet_band
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:20.116388+00:00
-- url     : https://prove2.me/submissions/19111de5-bf20-46f5-b5f9-92d05a97b44f

-- Generated from ChapterEnergyBandDecomposition.lean — theorem BookProof.EnergyBandDecomposition.measurableSet_band
import Mathlib
import Definitions.hex_7b.hex_16.Def_ChapterEnergyBandDecomposition
open BookProof.EnergyBandDecomposition



open MeasureTheory

variable {X : Type*} {E : X → ℝ} {ε : ℝ} {k : ℤ} {x : X}
theorem solution [MeasurableSpace X] (hE : Measurable E) (ε : ℝ) (k : ℤ) :
    MeasurableSet (band E ε k) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold band; first | fun_prop | continuity | measurability | simp_all | aesop)
