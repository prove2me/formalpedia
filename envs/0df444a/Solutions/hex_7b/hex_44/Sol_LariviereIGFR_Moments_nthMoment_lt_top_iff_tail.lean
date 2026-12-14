-- Prove2me | solution 1 for LariviereIGFR.Moments.nthMoment_lt_top_iff_tail
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:10.509761+00:00
-- url     : https://prove2.me/submissions/4a7a463f-8744-4b40-b8ec-ae1ea06ac123

import Mathlib
import Definitions.hex_72.hex_f1.Def_LariviereIGFR_Moments_Setting

open MeasureTheory ProbabilityTheory LariviereIGFR.Moments

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) (y : ℝ) (n : ℝ) (hn : 0 < n) :
    nthMoment μ n < ⊤ ↔ (∫⁻ x in Set.Ioi y, ENNReal.ofReal (x ^ n) ∂μ) < ⊤ := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact hnn
  have hleft : (∫⁻ x in Set.Iic y, ENNReal.ofReal (x ^ n) ∂μ) < ⊤ := by
    calc
      _ ≤ ∫⁻ _ in Set.Iic y, ENNReal.ofReal ((max y 0) ^ n) ∂μ := by
        apply setLIntegral_mono_ae' measurableSet_Iic
        filter_upwards [hnonneg] with x hx
        intro hxy
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx
          ((Set.mem_Iic.mp hxy).trans (le_max_left y 0)) hn.le)
      _ < ⊤ := setLIntegral_const_lt_top _ ENNReal.ofReal_ne_top
  rw [nthMoment, ← lintegral_add_compl _ (measurableSet_Iic : MeasurableSet (Set.Iic y)),
    Set.compl_Iic, ENNReal.add_lt_top, and_iff_right hleft]
