-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceBVHasPositivePhysicalDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:20:45.418814+00:00
-- url     : https://prove2.me/submissions/e35d0278-d59b-411e-b1a4-229aa036e5ac

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A Chapter 8 bounded-variation source which is not a negative
    subordinator has strictly positive physical drift. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by
  obtain ⟨F,A,hA,hAc,hAσ,hAν,_⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  have hA_BV : A.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation, HasBoundedVariationTriplet, hAσ, hAν] using hBV
  have hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t => A.X t w)) := by
    intro h
    apply D.excludesNegativeSubordinator
    filter_upwards [hA,h] with w hw hanti
    intro s t hst
    simpa only [hw s,hw t] using hanti hst
  have hDomain := (source_result81_levy_root_domain A hNot).2 1 (by norm_num)
  let b := Phi A.ψ 1 + 1
  have hΦ : 0 ≤ Phi A.ψ 1 := hDomain.1.2.1.1
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hb : 0 ≤ b := zero_le_one.trans hb1
  have hψb : 1 < A.ψ b := (hDomain.2 b hb).mp (by dsimp [b]; linarith)
  have hEq := bv_exponent_negative_jump_deficit_exact A hA_BV b hb1
  have hNN : 0 ≤ ∫ z in Iio (0 : ℝ), 1 - Real.exp (b * z) ∂A.ν := by
    apply setIntegral_nonneg measurableSet_Iio
    intro z hz
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb
      (show z < 0 from hz).le))
  have hd : 0 < A.drift := by
    by_contra! hbad
    have hp : A.drift * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbad hb
    linarith
  simpa only [SpectrallyNegativeLevy.drift, hAc, hAν, bvDrift, neg_neg] using hd
