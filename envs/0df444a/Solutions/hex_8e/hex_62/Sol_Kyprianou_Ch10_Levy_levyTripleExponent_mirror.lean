-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.levyTripleExponent_mirror
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T01:17:13.279488+00:00
-- url     : https://prove2.me/submissions/16ead12e-f201-41c0-8062-6cf845c25111

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Theorems.hex_54.hex_50.Thm_ProbabilityTheory_measurable_levyCompensatedIntegrand

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal

/-- F1-algebra: the mirror identity for the characteristic exponent.
    `levyTripleExponent T (-ξ) = levyTripleExponent T' ξ` with
    `T' = ⟨-T.drift, T.gaussianVariance, ν⁻, h⟩`. -/
theorem solution (T : ProbabilityTheory.LevyKhintchineTriple) (ξ : ℝ)
    (h : ProbabilityTheory.IsLevyMeasure (T.levyMeasure.map Neg.neg)) :
    Kyprianou.Ch01.levyTripleExponent T (-ξ) =
      Kyprianou.Ch01.levyTripleExponent
        ⟨-T.drift, T.gaussianVariance, T.levyMeasure.map Neg.neg, h⟩ ξ := by
  have hpt : ∀ x : ℝ, ProbabilityTheory.levyCompensatedIntegrand ξ (-x) =
      ProbabilityTheory.levyCompensatedIntegrand (-ξ) x := by
    intro x
    simp only [ProbabilityTheory.levyCompensatedIntegrand, abs_neg]
    have harg : ((-x : ℝ) : ℂ) * (ξ : ℂ) * Complex.I =
        (x : ℂ) * ((-ξ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
  have hmap : (∫ x, ProbabilityTheory.levyCompensatedIntegrand ξ x
        ∂(T.levyMeasure.map Neg.neg)) =
      ∫ x, ProbabilityTheory.levyCompensatedIntegrand (-ξ) x ∂T.levyMeasure := by
    rw [MeasureTheory.integral_map measurable_neg.aemeasurable
      (ProbabilityTheory.measurable_levyCompensatedIntegrand ξ).aestronglyMeasurable]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    exact hpt x
  simp only [Kyprianou.Ch01.levyTripleExponent]
  rw [hmap]
  ring_nf
