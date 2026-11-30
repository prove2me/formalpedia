-- Prove2me | solution 1 for Loeffen2008.Full.zero_barrier_bounded_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:57:27.24914+00:00
-- url     : https://prove2.me/submissions/26d9617c-aaff-4670-a13b-e86cf2beac1d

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
import Theorems.hex_bb.hex_c5.Thm_Loeffen2008_Full_positive_reflected_boundary_ratio
import Theorems.hex_fc.hex_6b.Thm_AvramDividend_Classical_p2m81_bv_root_scale_origin_pos_no_standing_public
import Theorems.hex_b9.hex_1c.Thm_AvramDividend_Classical_barrierSupValue_mono_barrier
import Theorems.hex_b0.hex_25.Thm_AvramDividend_Classical_barrierSupValue_zero_eq_iInf_reciprocal_of_finite
import Theorems.hex_fb.hex_80.Thm_AvramDividend_Classical_barrierStrategy_zero_boundary_of_positive_ratio_and_finite_deriv_limit
import Theorems.hex_24.hex_c9.Thm_AvramDividend_Classical_barrierStrategy_zero_boundary_of_positive_ratio_and_divergent_deriv
import Theorems.hex_f7.hex_11.Thm_AvramDividend_Classical_derivZeroPlus_eq_top_of_right_tendsto_atTop
import Theorems.hex_92.hex_23.Thm_AvramDividend_Classical_barrierValue_zero_of_derivZeroPlus_top
import Theorems.hex_45.hex_dd.Thm_AvramDividend_Classical_barrierValue_zero_eq_ratio_of_finite_derivZeroPlus
import Theorems.hex_dc.hex_b5.Thm_AvramDividend_Classical_derivZeroPlus_eq_coe_of_right_tendsto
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
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) (hBV : X.BoundedVariation) :
    0 ≤ barrierValue W 0 0 ∧
      dividendValue X q 0 (barrierStrategy X 0 0) = ENNReal.ofReal (barrierValue W 0 0) := by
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
  have hW0 := p2m81_bv_root_scale_origin_pos_no_standing_public X q φ hq hφ hroot W hW hBV
  have hb := Loeffen2008.Full.positive_reflected_boundary_ratio X hX hcomplete q hq W hW hreg
  have hfinite : barrierSupValue X 1 q ≠ ⊤ := by
    rw [(hb 1 zero_lt_one).2]
    exact ENNReal.ofReal_ne_top
  have hfinite0 : barrierSupValue X 0 q ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (barrierSupValue_mono_barrier X 0 1 q zero_le_one)
  have hInf := barrierSupValue_zero_eq_iInf_reciprocal_of_finite X q hfinite
  have hlim : Tendsto (fun a : ℝ => barrierSupValue X a q)
      (𝓝[>] (0 : ℝ)) (𝓝 (barrierSupValue X 0 q)) := by
    apply tendsto_order.2
    constructor
    · intro b hb0
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact lt_of_lt_of_le hb0 (barrierSupValue_mono_barrier X 0 a q (le_of_lt ha))
    · intro b hb0
      rw [hInf] at hb0
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp hb0
      have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr)] with a ha
      exact lt_of_le_of_lt (barrierSupValue_mono_barrier X a _ q (le_of_lt ha)) hn
  let v := (barrierSupValue X 0 q).toReal
  have hlimR : Tendsto (fun a : ℝ => (barrierSupValue X a q).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 v) :=
    (ENNReal.continuousAt_toReal hfinite0).tendsto.comp hlim
  have hratio : Tendsto (fun a : ℝ => W a / deriv W a)
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    apply hlimR.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [(hb a ha).2, ENNReal.toReal_ofReal (div_nonneg (hW.2.1 a (le_of_lt ha)) (hb a ha).1.le)]
  have hc : ContinuousWithinAt W (Ici (0 : ℝ)) 0 :=
    hW.2.2.1.continuousWithinAt (by simp)
  have hWlim : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) :=
    (hc.mono (by intro a ha; exact mem_Ici.mpr (le_of_lt (mem_Ioi.mp ha)))).tendsto
  have hscale : ∀ n : ℕ, barrierSupValue X (1 / ((n : ℝ) + 1)) q =
      ENNReal.ofReal (W (1 / ((n : ℝ) + 1)) / deriv W (1 / ((n : ℝ) + 1))) :=
    fun n => (hb _ (by positivity)).2
  by_cases hv : v = 0
  · have hzero := hv ▸ hratio
    have hdlim : Tendsto (fun a : ℝ => deriv W a) (𝓝[>] (0 : ℝ)) atTop := by
      apply tendsto_atTop.2
      intro M
      let K := max M 1
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hδ : 0 < W 0 / (2 * K) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        hWlim (lt_mem_nhds (show W 0 / 2 < W 0 by linarith)),
        hzero (gt_mem_nhds hδ)] with a ha hWa hr
      have hd := (hb a ha).1
      have hlt : W a < (W 0 / (2 * K)) * deriv W a := (div_lt_iff₀ hd).mp hr
      have hprod : (W 0 / (2 * K)) * K = W 0 / 2 := by field_simp
      have hKle : K ≤ deriv W a := by
        by_contra! h
        have hmul := mul_lt_mul_of_pos_left h hδ
        rw [hprod] at hmul
        exact (not_lt_of_ge (le_of_lt hWa)) (hlt.trans hmul)
      exact (le_max_left M 1).trans hKle
    refine ⟨?_, barrierStrategy_zero_boundary_of_positive_ratio_and_divergent_deriv X q W hscale hc hdlim⟩
    rw [barrierValue_zero_of_derivZeroPlus_top W (derivZeroPlus_eq_top_of_right_tendsto_atTop W hdlim)]
  · have hvpos : 0 < v := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
    have hdlim : Tendsto (fun a : ℝ => deriv W a) (𝓝[>] (0 : ℝ)) (𝓝 (W 0 / v)) := by
      apply (hWlim.div hratio hv).congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      have hWa : 0 < W a := (Loeffen2008.Full.general_positive_exit_ratio X hX hcomplete q hq W hW hreg a a ha (le_of_lt ha) le_rfl).1
      have hd := (hb a ha).1
      change W a / (W a / deriv W a) = deriv W a
      field_simp [hWa.ne', hd.ne']
    have hd0 : 0 < W 0 / v := div_pos hW0 hvpos
    refine ⟨?_, barrierStrategy_zero_boundary_of_positive_ratio_and_finite_deriv_limit X q W hscale hc _ hd0.ne' hdlim⟩
    rw [barrierValue_zero_eq_ratio_of_finite_derivZeroPlus W _ (derivZeroPlus_eq_coe_of_right_tendsto W _ hdlim)]
    exact div_nonneg hW0.le hd0.le
