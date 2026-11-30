-- Prove2me | solution 1 for Loeffen2008.Full.general_positive_exit_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:36:00.671792+00:00
-- url     : https://prove2.me/submissions/34280b44-9a02-4ef0-8b5f-e36a73c4d8a8

import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_29.hex_ce.Thm_AvramDividend_Classical_psi_quadratic_upper
import Theorems.hex_79.hex_3f.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_eventual_psi_bound
import Theorems.hex_a7.hex_ad.Thm_AvramDividend_Classical_positive_continuous_root_from_growth
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_88.hex_41.Thm_AvramDividend_Classical_levy_laplace_exponent_zero
import Theorems.hex_17.hex_21.Thm_Kyprianou_Ch08_StageB_source_result81_bv_exit_ratio_no_standing_public
import Theorems.hex_d5.hex_34.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio_unbounded_public
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      0 < W a ∧ twoSidedExitExpectation X q a x = ENNReal.ofReal (W x / W a) := by 
  have hGrowth : ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, b ≤ t → q < X.ψ t := by
    by_cases hBV : X.BoundedVariation
    · have hd : 0 < X.drift := by
        by_contra hn
        exact hX ⟨hBV, Or.inl (le_of_not_gt hn)⟩
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public X q hq hd hBV
    · exact chat04_psi_eventually_gt_of_unbounded_variation X q hq hBV
  obtain ⟨b, hb, hg⟩ := hGrowth
  let B := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hqb : ∀ t : ℝ, B ≤ t → q < X.ψ t :=
    fun t ht => hg t ((le_max_left b 1).trans ht)
  let C : ℝ := |X.c| + X.σ ^ 2 / 2 + ∫ y in Ioo (-1 : ℝ) 0, y ^ 2 ∂X.ν
  have hC : 0 ≤ C := by
    dsimp [C]
    have hi : 0 ≤ ∫ y in Ioo (-1 : ℝ) 0, y ^ 2 ∂X.ν :=
      integral_nonneg (fun y => sq_nonneg y)
    positivity
  have hquad : ∀ t : ℝ, B ≤ t → X.ψ t - q ≤ C * (1 + t ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (le_max_right b 1).trans ht
    have hp := psi_quadratic_upper X t ht1
    change X.ψ t ≤ C * t ^ 2 at hp
    calc
      X.ψ t - q ≤ C * t ^ 2 := by linarith
      _ ≤ C * (1 + t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hpos := scaleFunction_strict_pos_of_eventual_psi_bound X q W hW B C hB.le hqb hquad
  intro a x ha hx hxa
  refine ⟨hpos a ha, ?_⟩
  by_cases hBV : X.BoundedVariation
  · obtain ⟨φ, hφ, _, hroot⟩ :=
      positive_continuous_root_from_growth X.ψ q B hq hB
        (levy_laplace_exponent_continuousOn_nonnegative X)
        (levy_laplace_exponent_zero X) (hqb B le_rfl)
    exact Kyprianou.Ch08.StageB.source_result81_bv_exit_ratio_no_standing_public
      X q φ hq hφ hroot W hW hBV a x ha hx hxa
  · exact Kyprianou.Ch08.StageB.source_result81_upper_exit_ratio_unbounded_public
      X q hq W hW hBV a x ha hx hxa
