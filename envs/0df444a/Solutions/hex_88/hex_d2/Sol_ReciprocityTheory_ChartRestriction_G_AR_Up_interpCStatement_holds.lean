-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.interpCStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:05.377659+00:00
-- url     : https://prove2.me/submissions/23c89570-6f0a-45b3-8916-018faf2961b8

import Definitions.hex_a0.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigCellPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_19.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPf
import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Definitions.hex_53.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPf
import Definitions.hex_bc.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPf
import Definitions.hex_41.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPf
import Definitions.hex_b9.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustGPf
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Definitions.hex_28.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPf
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfT
import Definitions.hex_6b.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_ce.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_EtaStatementHolds
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Theorems.hex_0d.hex_f6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lact_rmul__89f1ed0b782e
import Theorems.hex_1b.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_normFactor_leftAction_holds
import Theorems.hex_e3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_normFactor_rightBorel_holds
import Theorems.hex_97.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_EtaPf_eta_holds
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_b6.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FrameMeasStatement_holds
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_closed
import Theorems.hex_b2.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_compact
import Theorems.hex_21.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_coord_ne_of_det
import Theorems.hex_64.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_contDiff
import Theorems.hex_f6.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_norm_le
import Theorems.hex_5b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_compact
import Theorems.hex_e4.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_levi
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_smooth
import Theorems.hex_9b.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ext_glue
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hormander_open
import Theorems.hex_d6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_isOpen_punct
import Theorems.hex_bb.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_iso_zero
import Theorems.hex_da.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_levi_unif
import Theorems.hex_75.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_norm_pair_sq_le
import Theorems.hex_80.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_continuousOn
import Theorems.hex_7c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_nonneg
import Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
import Theorems.hex_f4.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_sq_le_two
import Theorems.hex_38.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_bdd
import Theorems.hex_f1.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_zero
import Theorems.hex_c3.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_levi
import Theorems.hex_c6.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_smooth
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_05.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_bchar_ne_zero
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_62.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_coord_data
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_compact
import Theorems.hex_5b.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_levi
import Theorems.hex_91.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_nonneg
import Theorems.hex_f8.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_smooth
import Theorems.hex_8b.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_extF_hyp
import Theorems.hex_1d.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_inAt_of
import Theorems.hex_f3.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_integ_step
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_3b.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_metricW_of
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_27.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_cdAt
import Theorems.hex_3c.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_levi
import Theorems.hex_f2.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_cpt_diffAt
import Theorems.hex_ed.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_value_base
import Theorems.hex_dd.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_vanish_other
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_ea.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_cont
import Theorems.hex_98.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_cont
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_cd.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lunfold
import Theorems.hex_99.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_meas_indC
import Theorems.hex_9d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_ne
import Theorems.hex_f2.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cs_sq
import Theorems.hex_40.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_enorm_poin_le
import Theorems.hex_ef.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaSum
import Theorems.hex_d5.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_cpt
import Theorems.hex_65.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_pos
import Theorems.hex_35.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_rmul
import Theorems.hex_d4.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_meas_kaY
import Theorems.hex_0c.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_rmulDom
import Theorems.hex_ad.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sumBall_holds
import Theorems.hex_ec.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_extF_of
import Theorems.hex_79.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_interpC_of
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_ec.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_poin_of_inputs
import Theorems.hex_11.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_vanishAtS_holds
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
theorem interp_euclid (hU : IsOpen U) (e : V n → ℝ) (he : ContDiffOn ℝ ∞ e U)
    (hel : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (e w : ℂ)) y ξ).re)
    (hec : ∀ a, IsCompact {y | y ∈ U ∧ e y ≤ a}) (he0 : ∀ y ∈ U, 0 ≤ e y)
    (s : Fin n → V n → ℂ) (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n)
    (hgn : ∀ W : Set (V n), IsOpen W → W ⊆ U → W.Nonempty → ∃ y ∈ W, s k0 y ≠ 0)
    (ψ : V n → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hψl : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re)
    (ε : ℝ) (hε : 0 < ε) (hball : closedBall (0 : V n) (2 * ε) ⊆ U)
    (hiso : ∀ y ∈ closedBall (0 : V n) (2 * ε), (∀ k, s k y = 0) → y = 0)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ y ∈ closedBall (0 : V n) (2 * ε), ∀ ξ : Fin n → ℂ,
      c * ∑ j, ‖ξ j‖ ^ 2 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re) :
    ∃ F : V n → ℂ, DifferentiableOn ℂ F U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
        nsq s y ^ (-(n : ℝ))) < ⊤ := by
  set U' := {y | y ∈ U ∧ s k0 y ≠ 0} with hU'def
  have hU' : IsOpen U' := isOpen_punct hU (hs k0)
  obtain ⟨M, hM0, hM⟩ := wdb_cut_bdd (n := n) ε hε
  have hannpos : ∀ y ∈ ann (n := n) ε, 0 < nsq s y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; have h1 := hy.1; rw [h0, norm_zero] at h1; linarith
    by_contra hle
    have h0 : nsq s y = 0 := le_antisymm (not_lt.1 hle) (nsq_nonneg s y)
    apply hy0
    refine hiso y (by simpa using hy.2) fun k => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (s k y))).1 h0 k
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have hannU : ann (n := n) ε ⊆ U := fun y hy => hball (by simpa using hy.2)
  have hexpc : ContinuousOn (fun y => Real.exp (-wgt ψ s y)) (ann (n := n) ε) := by
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    exact (hψ.continuousOn.mono hannU).add (continuousOn_const.mul
      (((nsq_continuousOn hU hs).mono hannU).log fun y hy => (hannpos y hy).ne'))
  obtain ⟨B, hB⟩ := (ann_compact (n := n) ε).exists_bound_of_continuousOn hexpc
  set h : V n → ENNReal := (ann (n := n) ε).indicator fun _ => ENNReal.ofReal (M / c) with hdef
  have hhm : Measurable h := measurable_const.indicator (ann_closed ε).measurableSet
  have hb : ∀ y ∈ U', ∀ ξ : Fin n → ℂ,
      ENNReal.ofReal (‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤
        h y * ENNReal.ofReal (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re := by
    intro y hy ξ
    by_cases hya : y ∈ ann (n := n) ε
    · have hl := wgt_levi hU hψ hs k0 hy.1 hy.2 ξ
      have hp := hpos y (by simpa using hya.2) ξ
      have hcs := norm_pair_sq_le (fun j => wdb n j (cut ε hε) y) ξ
      have hMy := hM y
      rw [hdef, Set.indicator_of_mem hya, ← ENNReal.ofReal_mul (div_nonneg hM0 hc.le)]
      apply ENNReal.ofReal_le_ofReal
      have hξ : 0 ≤ ∑ j, ‖ξ j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
      calc ‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2
          ≤ (∑ j, ‖wdb n j (cut ε hε) y‖ ^ 2) * ∑ j, ‖ξ j‖ ^ 2 := hcs
        _ ≤ M * ∑ j, ‖ξ j‖ ^ 2 := mul_le_mul_of_nonneg_right hMy hξ
        _ = M / c * (c * ∑ j, ‖ξ j‖ ^ 2) := by field_simp
        _ ≤ M / c * (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re :=
            mul_le_mul_of_nonneg_left (hp.trans hl) (div_nonneg hM0 hc.le)
    · have hz : ∀ j, wdb n j (cut ε hε) y = 0 := by
        intro j
        apply wdb_cut_zero
        simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hya
        exact hya
      simp [hz]
  obtain ⟨G, hGd, hest⟩ := hormander_open hU' (epunct e (s k0)) (epunct_smooth hU he (hs k0))
    (epunct_levi hU he hel (hs k0)) (epunct_compact hU he hec he0 (hs k0))
    (wgt ψ s) (wgt_smooth hU hψ hs k0)
    (fun y hy ξ => (hψl y hy.1 ξ).trans (wgt_levi hU hψ hs k0 hy.1 hy.2 ξ))
    (cut ε hε) (cut_contDiff ε hε).contDiffOn h hhm hb
  have hRHS : ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y)) < ⊤ := by
    calc ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y))
        ≤ ∫⁻ y, (ann (n := n) ε).indicator
            (fun _ => ENNReal.ofReal (M / c) * ENNReal.ofReal B) y := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
          by_cases hya : y ∈ ann (n := n) ε
          · rw [hdef, Set.indicator_of_mem hya, Set.indicator_of_mem hya]
            have := hB y hya
            rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal this) zero_le
          · rw [hdef, Set.indicator_of_notMem hya, Set.indicator_of_notMem hya, zero_mul]
      _ = ENNReal.ofReal (M / c) * ENNReal.ofReal B * volume (ann (n := n) ε) :=
          lintegral_indicator_const (ann_closed ε).measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (ann_compact ε).measure_lt_top
  have hL : ∀ p ∈ U, ∃ ρ > 0, ball p ρ ⊆ U ∧
      ∫⁻ y in ball p ρ \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) < ⊤ := by
    intro p hp
    obtain ⟨ρ', hρ', hsub'⟩ := Metric.isOpen_iff.1 hU p hp
    have hcb : closedBall p (ρ' / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub'
    refine ⟨ρ' / 2, by positivity, ball_subset_closedBall.trans hcb, ?_⟩
    have hKc : ContinuousOn (fun y => Real.exp (ψ y) * nsq s y ^ n) (closedBall p (ρ' / 2)) :=
      ((Real.continuous_exp.comp_continuousOn hψ.continuousOn).mul
        ((nsq_continuousOn hU hs).pow n)).mono hcb
    obtain ⟨K, hK⟩ := (isCompact_closedBall p (ρ' / 2)).exists_bound_of_continuousOn hKc
    have hSm : MeasurableSet (ball p (ρ' / 2) \ {y | s k0 y = 0}) := by
      have := ((hs k0).continuousOn.mono (ball_subset_closedBall.trans hcb)).isOpen_inter_preimage
        isOpen_ball (isOpen_compl_singleton (x := (0 : ℂ)))
      exact this.measurableSet
    have hSU : ball p (ρ' / 2) \ {y | s k0 y = 0} ⊆ U' :=
      fun y hy => ⟨hcb (ball_subset_closedBall hy.1), hy.2⟩
    have hpt : ∀ y ∈ ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) ≤
        ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
          ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
      intro y hy
      have hNp := nsq_pos (hSU hy).2
      have hKy := hK y (ball_subset_closedBall hy.1)
      have hew : Real.exp (wgt ψ s y) = Real.exp (ψ y) * nsq s y ^ n := by
        rw [wgt, Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hNp, mul_comm (Real.log _)]
      have hK' : Real.exp (wgt ψ s y) ≤ |K| := by
        rw [hew]; exact (le_abs_self _).trans (by rw [Real.norm_eq_abs] at hKy; exact hKy.trans (le_abs_self K))
      have hA := sq_le_two (cut ε hε y) (G y)
      have hc1 := cut_norm_le ε hε y
      set A := ‖cut ε hε y - G y‖ ^ 2
      have hAe : 0 ≤ A * Real.exp (-wgt ψ s y) := by positivity
      have hprod : A * Real.exp (-wgt ψ s y) * Real.exp (wgt ψ s y) = A := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h2 : A ≤ |K| * (A * Real.exp (-wgt ψ s y)) := by
        have := mul_le_mul_of_nonneg_left hK' hAe
        rw [hprod] at this; linarith
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc2 : ‖cut ε hε y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (cut ε hε y)]
      nlinarith
    calc ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2)
        ≤ ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, (ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
            ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y))) :=
          setLIntegral_mono' hSm hpt
      _ = ENNReal.ofReal 2 * volume (ball p (ρ' / 2) \ {y | s k0 y = 0}) +
            ENNReal.ofReal (2 * |K|) * ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0},
              ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((measure_mono Set.diff_subset).trans_lt measure_ball_lt_top), ENNReal.mul_lt_top
            ENNReal.ofReal_lt_top ?_⟩
          exact ((lintegral_mono_set hSU).trans hest).trans_lt hRHS
  obtain ⟨F, hFd, hFeq⟩ := ext_glue hU (s k0) G (hs k0) hgn hGd hL
  refine ⟨F, hFd, ?_⟩
  have hnull := zeros_null hU (hs k0) hgn
  have hUsplit : U ⊆ U' ∪ {y | y ∈ U ∧ s k0 y = 0} := fun y hy => by
    by_cases h0 : s k0 y = 0
    · exact Or.inr ⟨hy, h0⟩
    · exact Or.inl ⟨hy, h0⟩
  calc ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ)))
      ≤ ∫⁻ y in U' ∪ {y | y ∈ U ∧ s k0 y = 0},
          ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_mono_set hUsplit
    _ ≤ (∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
            nsq s y ^ (-(n : ℝ)))) + ∫⁻ y in {y | y ∈ U ∧ s k0 y = 0},
            ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
        refine setLIntegral_congr_fun hU'.measurableSet (fun y hy => ?_)
        rw [hFeq hy, Real.rpow_def_of_pos (nsq_pos hy.2), mul_assoc, ← Real.exp_add]
        congr 3
        simp only [wgt]
        ring
    _ ≤ _ := hest
    _ < ⊤ := hRHS
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
theorem coord_step (hLU : LUStatement (E := E)) (hC : OmFConnStatement (E := E)) (Xa : ArchInM X)
    (Fl : FlatM X Xa) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (ho : IsOrth X x0)
    (hψs : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) (bb m : ℝ) (hbb : 0 < bb) (hbm : bb < m)
    (hmar : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (η : ℝ) (hη : 0 < η)
    (hstr : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (hLnn : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ leviO X x0 (phla X Xa.L) z ξ)
    (j : Fin Fl.δ) (b0 : Frame X.Ψ r) (hb0 : b0 ∈ Bor X.Ψ r) (hx : Fl.xs j = rmul x0 b0) :
    ∃ (ε : ℝ) (hε : 0 < ε), closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 ∧
      (∀ y ∈ closedBall (0 : V (nd X)) (2 * ε), (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0) ∧
      volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 ∧
      ∃ F : V (nd X) → ℂ, DifferentiableOn ℂ F (OmF X x0) ∧
        ∫⁻ y in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤ := by
  obtain ⟨hw, hs0, hdet⟩ := coord_data X hLU Xa Fl j x0 ho b0 hb0 hx
  have hw0 : X.IsSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1.1
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hx0 := orth_mem_dom X x0 ho
  have hO := ExF.isOpen_OmF X x0
  have h00 := zero_mem_OmF X x0 ho
  have hσd : DifferentiableAt ℂ (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 :=
    sig_cpt_diffAt X hw0 hs (by rw [cpt_zero]; exact hx0) (by rw [cpt_zero]; exact hw)
  have hσ0 : (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 = 0 := by
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 0) / Fl.w0 (cpt X x0 0)) = 0
    simp only [cpt_zero, hs0, zero_div]
    rfl
  obtain ⟨δ, hδ, hiso0⟩ := HE.iso_zero hσd.hasFDerivAt hdet hσ0
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hO 0 h00
  have hε : 0 < min (δ / 2) (ρ / 4) := lt_min (by positivity) (by positivity)
  have hε1 := min_le_left (δ / 2) (ρ / 4)
  have hε2 := min_le_right (δ / 2) (ρ / 4)
  have hball : closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)) ⊆ OmF X x0 := fun y hy =>
    hρU (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)))
  have hiso : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)),
      (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0 := by
    intro y hy hsy
    refine hiso0 y (mem_closedBall.2 ((mem_closedBall.1 hy).trans (by linarith))) ?_
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 y) / Fl.w0 (cpt X x0 y)) = 0
    simp only [hsy, zero_div]
    rfl
  obtain ⟨k0, hk0⟩ := HE.coord_ne_of_det (f := fun z => sig X Fl.w0 Fl.s (cpt X x0 z))
    (by have := Xa.n_ge; omega) hdet
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (OmF X x0) :=
    fun k => comp_cpt_diffOn X (hs k).1 x0
  have hk0' : ¬ (fun z => Fl.s k0 (cpt X x0 z)) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hk0
    filter_upwards [h] with z hz
    show Fl.s k0 (cpt X x0 z) / Fl.w0 (cpt X x0 z) = 0
    rw [show Fl.s k0 (cpt X x0 z) = 0 from hz, zero_div]
  have hgn := HE.hgn_of hO (hC r X x0 ho) (hsd k0) h00 hk0'
  have hm : 0 < m := hbb.trans hbm
  have hq : 0 < 1 - bb / m := by rw [sub_pos, div_lt_one hm]; exact hbm
  have hlevi : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) ≤
      (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) z ξ).re := by
    intro z hz ξ
    rw [psie_levi X x0 ho Xa.Fp Xa.L ψ hψs bb hz ξ]
    have h1 := hmar z hz ξ
    have h2 : bb * leviRh X x0 z ξ ≤ bb / m * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hbb.le hm.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hm.ne'] at this
    nlinarith
  have hψl : ∀ y ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y hy ξ)
    have := hstr y hy ξ
    have := hLnn y hy ξ
    exact mul_nonneg hq.le (by nlinarith)
  have hgL : ContDiffOn ℝ ∞ (fun w => phla X Xa.L (cpt X x0 w)) (OmF X x0) :=
    fun z hz => (phla_cpt_cdAt X x0 hz Xa.L).contDiffWithinAt
  obtain ⟨cL, hcL, hcLb⟩ := HE.levi_unif hO hgL (isCompact_closedBall _ _) hball
    (fun z hz ξ hξ => Xa.posL x0 hx0 z (hball hz) ξ hξ)
  have hc : 0 < (1 - bb / m) * (2 * η) * cL := by positivity
  have hpos : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)), ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (2 * η) * cL * ∑ j, ‖ξ j‖ ^ 2 ≤
        (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y (hball hy) ξ)
    have h1 := hcLb y hy ξ
    have h2 := hstr y (hball hy) ξ
    have h3 : (1 - bb / m) * (2 * η) * (cL * ∑ j, ‖ξ j‖ ^ 2) ≤
        (1 - bb / m) * (2 * η * leviO X x0 (phla X Xa.L) y ξ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hq.le
    nlinarith
  obtain ⟨F, hFd, hI⟩ := HE.interp_euclid hO (eF X x0) (eF_smooth X x0 ho) (eF_levi X x0 ho)
    (eF_compact X x0 ho) (fun y hy => eF_nonneg X x0 ho hy) (fun k z => Fl.s k (cpt X x0 z)) hsd k0
    hgn (psie X x0 Xa.Fp Xa.L ψ bb)
    (fun z hz => (psie_cdAt X x0 ho Xa.Fp Xa.L ψ hψs bb hz).contDiffWithinAt) hψl
    (min (δ / 2) (ρ / 4)) hε hball hiso _ hc hpos
  have hnull : volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 := by
    have hsub : {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} ⊆
        {y | y ∈ OmF X x0 ∧ Fl.s k0 (cpt X x0 y) = 0} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have h0 := hy.2
      unfold HE.nsq at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).1 h0 k0
        (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.1 this
    exact measure_mono_null hsub (HE.zeros_null hO (hsd k0) hgn)
  exact ⟨min (δ / 2) (ρ / 4), hε, hball, hiso, hnull, F, hFd, hI⟩
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronHolPsi_of (hE : ExtFStatement (E := E)) (hM : MeasInvStatement (E := E))
    (hV : VanishAtSStatement (E := E)) (hO : OrthoStatement (E := E)) (hLU : LUStatement (E := E))
    (hC : OmFConnStatement (E := E)) (hR : NfacRmulStatement (E := E))
    (hLa : NfacLactStatement (E := E)) : KronHolPsiStatement (E := E) := by
  intro r X Xa Fl _hPD ψ hψ hψs hψb hbm0 hstr0 hLnn j
  obtain ⟨bb, m, hbb4, hbm, hmar⟩ := hbm0
  obtain ⟨η, hη, hstr⟩ := hstr0
  obtain ⟨C0, hC0⟩ := hψb

  obtain ⟨x0, ho, b0, hb0, hx⟩ := hO r X (Fl.xs j) (Fl.xs_mem j)
  have hbbpos : 0 < bb := lt_of_le_of_lt (by positivity) hbb4

  obtain ⟨ε, hε, hball, hiso, hnull, F, hFd, hI⟩ :=
    coord_step (X := X) hLU hC Xa Fl ψ x0 ho (hψs x0 ho) bb m hbbpos hbm (hmar x0 ho) η hη (hstr x0 ho)
      (hLnn x0 ho) j b0 hb0 hx
  have hint := integ_step (X := X) x0 ho Xa Fl ψ (hψs x0 ho) bb ε hε hball hnull F hI

  obtain ⟨P, hBE, hPF⟩ :=
    hE r X x0 ho Xa.Fp F hFd (extF_hyp (X := X) x0 ho Xa.Fp ψ C0 hC0 bb hbbpos.le F hint)
  obtain ⟨hw, hs0, hdet⟩ := coord_data (X := X) hLU Xa Fl j x0 ho b0 hb0 hx
  have hP1 : P x0 = 1 :=
    value_base (X := X) hV x0 ho Xa Fl ψ (hψs x0 ho) bb ε hε hball F hFd hI P hPF hw hs0 hdet
  have hMW := metricW_of hR hLa hO hLU X Xa.Fp ψ hψ hψs ⟨C0, hC0⟩
  refine ⟨x0, Wpsi X Xa.Fp ψ, bb, F, P, 1, ho, hMW.1, hMW.2, ?_, hbb4, hFd,
    inAt_of (X := X) x0 Xa.Fp ψ bb F hint, hBE, hPF, X.Γ.one_mem, ?_, ?_⟩
  · intro x hx'
    simp [Wpsi, hx']
  · rw [lact_one (X := X), hx, hBE.2 x0 (orth_mem_dom (X := X) x0 ho) b0 hb0, hP1, mul_one]
    exact bchar_ne_zero (X := X) hb0 Xa.Fp
  · intro γ hγ j' hne
    exact vanish_other (X := X) hV hM hO hLU hR Xa Fl ψ C0 hC0 bb hbbpos.le x0 ho b0 hb0 j hx ε hε hball
      hiso hnull F hI P hBE hPF hγ j' hne
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronHolPsi_of_frameMeas (hF : FrameMeasStatement (E := E)) : KronHolPsiStatement (E := E) :=
  IW.kronHolPsi_of (extF_of lu_holds hF) measInv_holds vanishAtS_holds ortho_holds lu_holds
    OmFConnStatement_holds normFactor_rightBorel_holds normFactor_leftAction_holds
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronHolPsiStatement_holds : KronHolPsiStatement (E := E) :=
  kronHolPsi_of_frameMeas (FrameMeasStatement_holds (E := E))
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem interpC_of_poin (hP : PoinStatement (E := E))
    (hη : ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X), ∃ η : ℝ, 0 < η ∧ ∀ x0, IsOrth X x0 →
      ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ +
          leviO X x0 (fun x => (1 + Xa.c1 / Xa.a1) * Xa.ps0 x) z ξ) :
    InterpCStatement (E := E) := interpC_of hP kronHolPsiStatement_holds hη
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem ff_holds : FFStatement (E := E) := by
  intro r X x0 la W bb F P H FF hFF
  obtain ⟨hx0, hPD, hW, -, hbb, -, hA, hP, hPF⟩ := H
  classical
  obtain ⟨D⟩ := ExtFPf.luData_of lu_holds X x0 hx0
  have hs : 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb := by
    have : 0 ≤ 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨C1, hC1, hsum⟩ := kaSum X hx0 hPD hs
  have hsumY : ∀ y ∈ X.dom, ∑' γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 y)) ≤ C1 := by
    intro y hy
    have hb := FrameDegreeData.bOf_mem X hy
    have ho : IsOrth X (rmul y (FrameDegreeData.bOf X y)) := FrameDegreeData.ortho_bOf X hy
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) (hsum _ ho)
    rw [lact_rmul' γ.1 y (FrameDegreeData.bOf X y),
      kaY_rmul X hx0 ((PairUnfoldPf.lact_mem_dom_iff X γ.2 y).2 hy) hb]
  set Pd := X.dom.indicator P with hPd
  have hPdm : Measurable Pd := PairUnfoldPf.meas_indC X hP.1.continuousOn
  set ψ : Frame X.Ψ r → ℝ≥0∞ := fun y => ‖Pd y‖ₑ ^ 2 * W y / ENNReal.ofReal (kaY X x0 bb y) with hψ
  have hψm : Measurable ψ :=
    ((hPdm.enorm.pow_const 2).mul hW.1).div (meas_kaY X x0 bb).ennreal_ofReal
  have hψB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul y b) = ψ y := by
    intro y hy b hb
    have hyb : rmul y b ∈ X.dom := rmulDom X hb hy
    simp only [hψ, hPd, Set.indicator_of_mem hyb, Set.indicator_of_mem hy, hP.2 y hy b hb,
      hW.2.1 y hy b hb, kaY_rmul X hx0 hy hb]
    have hpos : 0 < ‖bchar la b‖ ^ 2 := pow_pos (norm_pos_iff.2 (bchar_ne X la hb)) 2
    have h0 : ENNReal.ofReal (‖bchar la b‖ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
    have ht : ENNReal.ofReal (‖bchar la b‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc : ‖bchar la b‖ₑ ^ 2 = ENNReal.ofReal (‖bchar la b‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [enorm_mul, mul_pow, hc]
    congr 1
    rw [ENNReal.div_eq_inv_mul]
    calc ENNReal.ofReal (‖bchar la b‖ ^ 2) * ‖P y‖ₑ ^ 2 * ((ENNReal.ofReal (‖bchar la b‖ ^ 2))⁻¹ * W y)
        = (ENNReal.ofReal (‖bchar la b‖ ^ 2) * (ENNReal.ofReal (‖bchar la b‖ ^ 2))⁻¹) *
            (‖P y‖ₑ ^ 2 * W y) := by ring
      _ = ‖P y‖ₑ ^ 2 * W y := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul]
  have hpt : ∀ z ∈ FF, ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ≤
      C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) := by
    intro z hz
    have hy : cpt X x0 z ∈ X.dom := hFF.2.1 hz
    have hk0 : ∀ γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) ≠ 0 := fun γ =>
      (ENNReal.ofReal_pos.2 (kaY_pos _ _ _ _)).ne'
    have hkt : ∀ γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) ≠ ⊤ := fun _ =>
      ENNReal.ofReal_ne_top
    have hcs := cs_sq (fun γ : X.Γ => ‖P (lact γ.1 (cpt X x0 z))‖ₑ)
      (fun γ => ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z)))) hk0 hkt
    have h1 : ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) ≤
        (∑' γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ) ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      exact pow_le_pow_left₀ zero_le (enorm_poin_le X la P _) 2
    have h2 : ∀ γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ ^ 2 /
        ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) * W (cpt X x0 z) =
          ψ (lact γ.1 (cpt X x0 z)) := by
      intro γ
      have hγy : lact γ.1 (cpt X x0 z) ∈ X.dom := (PairUnfoldPf.lact_mem_dom_iff X γ.2 _).2 hy
      simp only [hψ, hPd, Set.indicator_of_mem hγy, hW.2.2 γ.1 γ.2 _ hy]
      rw [ENNReal.mul_div_right_comm]
    calc ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z)
        ≤ ((∑' γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ ^ 2 /
            ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z)))) * C1) * W (cpt X x0 z) :=
          mul_le_mul_of_nonneg_right
            (h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (hsumY _ hy) zero_le))) zero_le
      _ = C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) := by
          rw [← tsum_congr h2, ENNReal.tsum_mul_right]; ring
  have hmeasγ : ∀ γ : X.Γ, AEMeasurable (fun z => ψ (lact γ.1 (cpt X x0 z)))
      ((muF X x0).restrict FF) := fun γ =>
    (hψm.comp ((PairUnfoldPf.lact_cont X γ.1).comp (PairUnfoldPf.cpt_cont X x0)).measurable).aemeasurable
  have hunf := PairUnfoldPf.lunfold D FF measInv_holds hx0 hFF ψ hψm hψB
  have hrhs : ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) ∂muF X x0 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ExtFPf.ae_OmF] with z hz
    have hyd : cpt X x0 z ∈ X.dom := hz
    simp only [hψ, hPd, Set.indicator_of_mem hyd, hPF z hz, kaY_cpt X hx0]
    rw [ENNReal.ofReal_div_of_pos (by unfold kaF; exact Real.exp_pos _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.mul_div_right_comm]
  unfold InFF
  calc ∫⁻ z in FF, ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ∂muF X x0
      ≤ ∫⁻ z in FF, C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0 := setLIntegral_mono' hFF.1 hpt
    _ = C1 * ∑' γ : X.Γ, ∫⁻ z in FF, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0 := by
        rw [lintegral_const_mul' _ _ hC1.ne, lintegral_tsum hmeasγ]
    _ = C1 * ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 := by rw [hunf]
    _ < ⊤ := ENNReal.mul_lt_top hC1 (by rw [hrhs]; exact hA)
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem poin_holds : PoinStatement (E := E) :=
  poin_of_inputs lu_holds PoinPf.sumBall_holds PoinPf.ff_holds
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem interpC_of_eta (hη : EtaStatement (E := E)) : InterpCStatement (E := E) :=
  interpC_of_poin (poin_holds (E := E)) hη
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : InterpCStatement (E := E) := by
  exact interpC_of_eta (EtaPf.eta_holds (E := E))
