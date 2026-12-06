-- Prove2me | solution 1 for GlobalTheory.kronSolve
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:35.725047+00:00
-- url     : https://prove2.me/submissions/4ef87962-4317-4d96-90fa-e3c77f1ab811

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
import Theorems.hex_1b.hex_f2.Thm_GlobalTheory_KronSolve_integrand_eq
import Theorems.hex_99.hex_38.Thm_GlobalTheory_KronSolve_levi_weight
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_KronSolve_weight_contDiffOn
import Theorems.hex_d0.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_T_cd
import Theorems.hex_86.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_eF_contDiffAt
import Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isCompact_subF
import Theorems.hex_0f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_leviT_nonneg
import Theorems.hex_49.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_levi_rhF_nonneg
import Theorems.hex_0d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_contDiffAt
import Theorems.hex_fc.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_nonneg
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_closed
import Theorems.hex_b2.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_compact
import Theorems.hex_21.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_coord_ne_of_det
import Theorems.hex_64.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_contDiff
import Theorems.hex_f6.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_norm_le
import Theorems.hex_0c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_one
import Theorems.hex_71.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_zero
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
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_38.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_bdd
import Theorems.hex_f1.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_zero
import Theorems.hex_c3.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_levi
import Theorems.hex_c6.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_smooth
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_d0.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_measurable_densF
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : (∀ (r : ℕ) (X : Data E r) (la L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (bb m η : ℝ), 0 < nd X → IsOrth X x0 → X.IsSec L w0 → (∀ k, X.IsSec L (s k)) → ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0) → 0 ≤ bb → bb < m → 0 < η → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, m * leviRh X x0 z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ - (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ) → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 2 * η * leviO X x0 (phla X L) z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ - (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ) → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, ξ ≠ 0 → 0 < leviO X x0 (phla X L) z ξ) → w0 x0 ≠ 0 → (∀ k, s k x0 = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => s k (cpt X (x0) z) / w0 (cpt X (x0) z) : V (nd X))) 0).det ≠ 0 → ∃ (ε : ℝ) (χ F : V (nd X) → ℂ), 0 < ε ∧ Metric.closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 ∧ (∀ z ∈ Metric.closedBall (0 : V (nd X)) (2 * ε), (∀ k, s k (cpt X x0 z) = 0) → z = 0) ∧ Continuous χ ∧ (∀ z, ‖z‖ ≤ ε → χ z = 1) ∧ (∀ z, 2 * ε ≤ ‖z‖ → χ z = 0) ∧ DifferentiableOn ℂ F (OmF X x0) ∧ ∫⁻ z, ENNReal.ofReal (‖χ z - F z‖ ^ 2 * Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z * (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) ∂muF X x0 < ⊤) := by
  intro r X la L w0 s ψ x0 bb m η hn ho hw0 hs hψ hbb hbm hη hm h2 hL hw00 hs0 hdet
  have hU := OntoB.isOpen_OmF X x0
  have h0 := IW.zero_mem_OmF X x0 ho
  have hc0 := IW.cpt_zero X x0
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => s k (cpt X x0 z)) (OmF X x0) :=
    fun k => OntoB.hol_comp X x0 (hs k).1
  have hwd : DifferentiableOn ℂ (fun z => w0 (cpt X x0 z)) (OmF X x0) := OntoB.hol_comp X x0 hw0.1
  set f : V (nd X) → V (nd X) := fun z =>
    (WithLp.toLp 2 fun k => s k (cpt X x0 z) / w0 (cpt X x0 z) : V (nd X)) with hf
  have hfd : DifferentiableAt ℂ f 0 := by
    rw [differentiableAt_euclidean]
    intro k
    have hne : w0 (cpt X x0 0) ≠ 0 := by rw [hc0]; exact hw00
    have h1 := (hsd k).differentiableAt (hU.mem_nhds h0)
    have h2 := (hwd.differentiableAt (hU.mem_nhds h0)).inv hne
    have h3 := h1.mul h2
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [hf, div_eq_mul_inv]
  have hf0 : f 0 = 0 := by
    ext k
    simp [hf, hc0, hs0 k]
  obtain ⟨δ, hδ, hiso⟩ := HE.iso_zero hfd.hasFDerivAt hdet hf0
  obtain ⟨k0, hk0⟩ := HE.coord_ne_of_det (f := f) hn hdet
  have hk0' : ¬ (fun z => s k0 (cpt X x0 z)) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hk0
    filter_upwards [h] with z hz
    have hz' : s k0 (cpt X x0 z) = 0 := hz
    simp [hf, hz']
  have hgn := HE.hgn_of hU (OmFConnStatement_holds r X x0 ho) (hsd k0) h0 hk0'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  set ε : ℝ := min δ ρ / 4 with hεdef
  have hmin : 0 < min δ ρ := lt_min hδ hρ
  have hε : 0 < ε := by positivity
  have hε1 : 2 * ε ≤ δ := by have := min_le_left δ ρ; linarith
  have hε2 : 2 * ε < ρ := by have := min_le_right δ ρ; linarith
  have hcb : Metric.closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 :=
    (Metric.closedBall_subset_ball hε2).trans hball
  have hiso' : ∀ z ∈ Metric.closedBall (0 : V (nd X)) (2 * ε),
      (∀ k, s k (cpt X x0 z) = 0) → z = 0 := by
    intro z hz hsz
    refine hiso z (Metric.closedBall_subset_closedBall hε1 hz) ?_
    ext k
    simp [hf, hsz k]
  have hW := KronSolve.weight_contDiffOn X la L ψ x0 bb hψ
  have hWpos : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, ξ ≠ 0 →
      0 < (leviV (nd X) (fun w => ((KronSolve.weight X la L ψ x0 bb w : ℝ) : ℂ)) z ξ).re := by
    intro z hz ξ hξ
    rw [KronSolve.levi_weight X la L ψ x0 bb hψ hz ξ]
    have a1 := hm z hz ξ
    have a2 := h2 z hz ξ
    have a3 := hL z hz ξ hξ
    set Q := leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ -
      (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ
    set R := leviRh X x0 z ξ
    have hQ : 0 < Q := lt_of_lt_of_le (by positivity) a2
    have hm0 : 0 < m := lt_of_le_of_lt hbb hbm
    have : 0 < m * (Q - bb * R) := by
      have b1 : 0 < (m - bb) * Q := mul_pos (by linarith) hQ
      have b2 : 0 ≤ bb * (Q - m * R) := mul_nonneg hbb (by linarith)
      nlinarith
    exact (mul_pos_iff_of_pos_left hm0).1 this
  have hWnn : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => ((KronSolve.weight X la L ψ x0 bb w : ℝ) : ℂ)) z ξ).re := by
    intro z hz ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [leviV]
    · exact (hWpos z hz ξ hξ).le
  obtain ⟨c, hc, hunif⟩ := HE.levi_unif hU hW (isCompact_closedBall (0 : V (nd X)) (2 * ε)) hcb
    (fun z hz => hWpos z (hcb hz))
  have he : ContDiffOn ℝ ∞ (eF X x0) (OmF X x0) :=
    fun z hz => (ExF.eF_contDiffAt X x0 ho hz).contDiffWithinAt
  have hel : ∀ y ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => ((eF X x0 w : ℝ) : ℂ)) y ξ).re := by
    intro y hy ξ
    have e1 : (fun y : V (nd X) => ((eF X x0 y : ℝ) : ℂ)) =
        fun y => ((rhF X x0 y + Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ) := rfl
    rw [e1, Y.LocalMaximumSecondDerivative.leviV_ofReal_add
      ((ExF.rhF_contDiffAt X x0 ho hy).of_le HE.two_le_inf)
      (ExF.T_cd.contDiffAt.of_le HE.two_le_inf) ξ, Complex.add_re]
    exact add_nonneg (ExF.levi_rhF_nonneg X x0 ho hy ξ) (ExF.leviT_nonneg _ ξ)
  have he0 : ∀ y ∈ OmF X x0, 0 ≤ eF X x0 y := fun y hy =>
    add_nonneg (ExF.rhF_nonneg X x0 ho hy) (Real.log_nonneg (by nlinarith [sq_nonneg ‖y‖]))
  obtain ⟨F, hFd, hF⟩ := HE.interp_euclid hU (eF X x0) he hel (ExF.isCompact_subF X x0 ho) he0
    (fun k w => s k (cpt X x0 w)) hsd k0 hgn (KronSolve.weight X la L ψ x0 bb) hW hWnn ε hε hcb hiso'
    c hc hunif
  refine ⟨ε, HE.cut ε hε, F, hε, hcb, hiso', (HE.cut_contDiff ε hε).continuous,
    fun z hz => HE.cut_one ε hε hz, fun z hz => HE.cut_zero ε hε hz, hFd, ?_⟩
  refine lt_of_eq_of_lt ?_ hF
  unfold muF
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (OntoC.measurable_densF X x0)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (OntoB.densF_pos hz).le, KronSolve.integrand_eq X la L ψ x0 bb s _ hz]
