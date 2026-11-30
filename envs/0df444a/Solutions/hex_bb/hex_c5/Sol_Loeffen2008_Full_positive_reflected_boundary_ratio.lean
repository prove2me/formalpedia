-- Prove2me | solution 1 for Loeffen2008.Full.positive_reflected_boundary_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:48:50.708313+00:00
-- url     : https://prove2.me/submissions/28b15ea5-56e7-4cc1-a814-45acb9809c46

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
import Theorems.hex_60.hex_fb.Thm_Loeffen2008_Full_general_positive_exit_ratio
import Theorems.hex_4e.hex_9c.Thm_Loeffen2008_Full_general_barrierSupValue_le_closed_form_of_trueExit
import Theorems.hex_ca.hex_ca.Thm_AvramDividend_Classical_chat04_twoSidedExitExpectation_eq_corrected
import Theorems.hex_a6.hex_c3.Thm_AvramDividend_Classical_corrected_exit_exp_bound_at_positive_root
import Theorems.hex_6c.hex_3f.Thm_AvramDividend_Classical_unbounded_fixedroot_scale_decay_of_corrected_exit_estimates
import Theorems.hex_d9.hex_75.Thm_AvramDividend_Classical_exit_decay_implies_tilted_monotone
import Theorems.hex_30.hex_8e.Thm_AvramDividend_Classical_scale_deriv_pos_of_normalized_monotone
import Theorems.hex_55.hex_17.Thm_AvramDividend_Classical_hasDerivAt_pos_eventually_forward_scale_gap
import Theorems.hex_dd.hex_6f.Thm_AvramDividend_Classical_hasDerivAt_pos_eventually_backward_scale_gap
import Theorems.hex_31.hex_9d.Thm_AvramDividend_Classical_reflected_reward_of_renewal_finite_difference_sandwich
import Theorems.hex_bf.hex_bd.Thm_AvramDividend_Classical_chat12_barrierSupValue_ge_closed_form_of_trueExit
import Theorems.hex_a9.hex_bb.Thm_AvramDividend_Classical_firstRecord_geometric_ENNReal_eq_ofReal_ratio
import Theorems.hex_8a.hex_b7.Thm_AvramDividend_Classical_stopped_renewal_geometric_scale_ratio_upper
import Theorems.hex_7e.hex_f8.Thm_AvramDividend_Classical_stopped_renewal_geometric_scale_ratio_lower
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
    ∀ a : ℝ, 0 < a →
      0 < deriv W a ∧ barrierSupValue X a q = ENNReal.ofReal (W a / deriv W a) := by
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
  obtain ⟨φ, hφ, _, hroot⟩ :=
    positive_continuous_root_from_growth X.ψ q B hq hB
      (levy_laplace_exponent_continuousOn_nonnegative X)
      (levy_laplace_exponent_zero X) (hqb B le_rfl)
  have hpos : ∀ y : ℝ, 0 < y → 0 < W y := fun a ha =>
    (Loeffen2008.Full.general_positive_exit_ratio X hX hcomplete q hq W hW hreg a a ha ha.le le_rfl).1
  have hExit : ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
    twoSidedExitExpectationCorrected X q a x = ENNReal.ofReal (W x / W a) := by
    intro a x ha hx hxa
    rw [← chat04_twoSidedExitExpectation_eq_corrected X q a x]
    exact (Loeffen2008.Full.general_positive_exit_ratio X hX hcomplete q hq W hW hreg a x ha hx hxa).2
  have hBound : ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
    twoSidedExitExpectationCorrected X q a x ≤
      ENNReal.ofReal (Real.exp (-(φ * (a - x)))) := by
    intro a x ha hx hxa
    exact corrected_exit_exp_bound_at_positive_root X q hq φ hφ hroot a x ha hx hxa
  have hscale := unbounded_fixedroot_scale_decay_of_corrected_exit_estimates X q W hpos φ hExit hBound
  have htilt := exit_decay_implies_tilted_monotone W φ (by simpa only [neg_mul] using hscale)
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x := fun x hx =>
    (ContDiffOn.differentiableOn_one hreg).differentiableAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx))
  have hderiv := scale_deriv_pos_of_normalized_monotone W φ hφ hpos htilt hdiff
  intro a ha
  have hd := hderiv a ha
  have hD : HasDerivAt W (deriv W a) a := (hdiff a ha).hasDerivAt
  refine ⟨hd, reflected_reward_of_renewal_finite_difference_sandwich W a (deriv W a) hD hd.ne' _ ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ha),
      hasDerivAt_pos_eventually_backward_scale_gap W a (deriv W a) hD hd] with ε hε hεa hgap
    have he : 0 < ε := hε
    have hleft : 0 ≤ a - ε := by linarith
    have hp : 0 ≤ W (a - ε) / W a := div_nonneg (hW.2.1 _ hleft) (hpos a ha).le
    have hplt : W (a - ε) / W a < 1 := (div_lt_one (hpos a ha)).2 (by linarith)
    have hx := hExit a (a - ε) ha hleft (by linarith)
    have hr := chat12_barrierSupValue_ge_closed_form_of_trueExit X q a ε hq ha he _ hp (by
      simpa [twoSidedExitExpectationCorrected, twoSidedExitUpTimeCorrected, twoSidedExitDownTimeCorrected,
        show a - (a - ε) = ε by ring, show -(a - ε) = ε - a by ring] using hx)
    rw [firstRecord_geometric_ENNReal_eq_ofReal_ratio ε _ he.le hp hplt,
      stopped_renewal_geometric_scale_ratio_lower W a ε (hpos a ha).ne' hgap.ne'] at hr
    exact hr
  · filter_upwards [self_mem_nhdsWithin,
      hasDerivAt_pos_eventually_forward_scale_gap W a (deriv W a) hD hd] with ε hε hgap
    have he : 0 < ε := hε
    have hright : 0 < W (a + ε) := hpos _ (by linarith)
    have hp : 0 ≤ W a / W (a + ε) := div_nonneg (hpos a ha).le hright.le
    have hplt : W a / W (a + ε) < 1 := (div_lt_one hright).2 (by linarith)
    have hx := hExit (a + ε) a (by linarith) ha.le (by linarith)
    have hr := Loeffen2008.Full.general_barrierSupValue_le_closed_form_of_trueExit X q hq a ε ha he _ hp (by
      simpa [twoSidedExitExpectationCorrected, twoSidedExitUpTimeCorrected, twoSidedExitDownTimeCorrected,
        show a + ε - a = ε by ring] using hx)
    have hden : 0 < 1 - W a / W (a + ε) := sub_pos.mpr hplt
    have hsub : ENNReal.ofReal (1 - W a / W (a + ε)) = 1 - ENNReal.ofReal (W a / W (a + ε)) := by
      simpa using ENNReal.ofReal_sub (1 : ℝ) hp
    rw [← hsub, ← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul he.le,
      ← div_eq_mul_inv, stopped_renewal_geometric_scale_ratio_upper W a ε hright.ne' hgap.ne'] at hr
    exact hr
