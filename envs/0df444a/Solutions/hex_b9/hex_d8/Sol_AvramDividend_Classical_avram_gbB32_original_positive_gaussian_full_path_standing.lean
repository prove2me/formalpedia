-- Prove2me | solution 1 for AvramDividend.Classical.avram_gbB32_original_positive_gaussian_full_path_standing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-16T18:52:06.359679+00:00
-- url     : https://prove2.me/submissions/3cea83d5-5347-4fa4-8aef-00f1674c1e58

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ab.hex_ab.Thm_AvramDividend_Classical_avram_gbB29_positive_drift_gaussian_sigma1_witness
import Theorems.hex_cd.hex_f1.Thm_AvramDividend_Classical_canonical_drifted_brownian_zero_continuous
import Theorems.hex_8f.hex_ab.Thm_AvramDividend_Classical_avram_wave3_04_gaussian_drifted_unit_integrable
import Theorems.hex_2f.hex_5d.Thm_AvramDividend_Classical_positive_gaussian_standing_and_unbounded_variation
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
theorem solution :
    ∃ (𝓕 : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (Y : SpectrallyNegativeLevy gaussianLimit 𝓕),
      (∀ t ω, Y.X t ω =
        brownian t ω - brownian 0 ω + 2 * (t : ℝ)) ∧
      Y.c = 2 ∧ Y.σ = 1 ∧ Y.ν = 0 ∧
      Y.Standing ∧ ¬ Y.BoundedVariation ∧
      (∀ ω, Continuous (fun t : ℝ≥0 => Y.X t ω)) := by 
  obtain ⟨𝓕, Y, hYpath, hYc, hYσ, hYν⟩ :=
    avram_gbB29_positive_drift_gaussian_sigma1_witness
  have hI : Integrable (Y.X 1) gaussianLimit := by
    have hbase := avram_wave3_04_gaussian_drifted_unit_integrable
    have hconst : Integrable
        (fun (_ : ℝ≥0 → ℝ) => (3 : ℝ)) gaussianLimit :=
      integrable_const 3
    have hsum := hbase.add hconst
    have heq : Y.X 1 = (fun ω : ℝ≥0 → ℝ =>
        (brownian 1 ω - brownian 0 ω - (1 : ℝ)) + 3) := by
      funext ω
      rw [hYpath]
      norm_num
      ring
    rw [heq]
    exact hsum
  obtain ⟨hStanding, hUBV⟩ :=
    positive_gaussian_standing_and_unbounded_variation Y
      (by rw [hYσ]; norm_num) hI
  have hContinuous : ∀ ω, Continuous (fun t : ℝ≥0 => Y.X t ω) := by
    intro ω
    have hBrown := (canonical_drifted_brownian_zero_continuous ω).2
    have ht : Continuous (fun t : ℝ≥0 => (t : ℝ)) := by fun_prop
    have hShift : Continuous (fun t : ℝ≥0 =>
        (brownian t ω - brownian 0 ω - (t : ℝ)) + 3 * (t : ℝ)) :=
      hBrown.add (continuous_const.mul ht)
    convert hShift using 1
    funext t
    rw [hYpath]
    ring
  exact ⟨𝓕, Y, hYpath, hYc, hYσ, hYν, hStanding, hUBV, hContinuous⟩
