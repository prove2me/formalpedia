-- Prove2me | solution 1 for BookProof.EnergyBandDecomposition.lintegral_eq_tsum_band
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:37:13.111975+00:00
-- url     : https://prove2.me/submissions/58cc3dad-ead6-498f-ab82-d208b5578d06

-- Generated from ChapterEnergyBandDecomposition.lean — solution of BookProof.EnergyBandDecomposition.lintegral_eq_tsum_band
import Mathlib
import Definitions.hex_7b.hex_16.Def_ChapterEnergyBandDecomposition
import Theorems.hex_59.hex_92.Thm_BookProof_EnergyBandDecomposition_measurableSet_band
import Theorems.hex_43.hex_e1.Thm_BookProof_EnergyBandDecomposition_band_pairwise_disjoint
import Theorems.hex_88.hex_c8.Thm_BookProof_EnergyBandDecomposition_iUnion_band
open BookProof.EnergyBandDecomposition




open MeasureTheory

variable {X : Type*} {E : X → ℝ} {ε : ℝ} {k : ℤ} {x : X}

variable {X : Type*} {E : X → ℝ} {ε : ℝ} {k : ℤ} {x : X}

set_option maxHeartbeats 1000000 in
theorem solution [MeasurableSpace X] {μ : Measure X} (hε : 0 < ε)
    (hE : Measurable E)
    (f : X → ℂ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ∑' k : ℤ, ∫⁻ x in band E ε k, ‖f x‖ₑ ^ 2 ∂μ := by

  have hdisj : Pairwise (Function.onFun Disjoint (band E ε)) := band_pairwise_disjoint hε E
  have hmeas : ∀ k : ℤ, MeasurableSet (band E ε k) := fun k => measurableSet_band hE ε k
  rw [← lintegral_iUnion hmeas hdisj, iUnion_band hε E, Measure.restrict_univ]
