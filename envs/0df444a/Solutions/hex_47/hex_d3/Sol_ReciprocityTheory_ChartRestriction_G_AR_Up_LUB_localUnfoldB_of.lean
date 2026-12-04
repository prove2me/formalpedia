-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.LUB.localUnfoldB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:38.405199+00:00
-- url     : https://prove2.me/submissions/970a3582-6ade-4d28-93b9-ac0cf4425804

import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldPfC
import Definitions.hex_db.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldStatementPf
import Theorems.hex_7d.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_densF_meas
import Theorems.hex_24.hex_b5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_countable___ab97de32dd45
import Theorems.hex_09.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_rmul__da3d10a12e1f
import Theorems.hex_f1.hex_16.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___diffOn_a7027ba2f598
import Theorems.hex_3f.hex_62.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___injOn_52a971afe586
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_31.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FSM_atMostOnce
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_62.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_cpt
import Theorems.hex_d3.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_lact
import Theorems.hex_55.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_lact
import Theorems.hex_c6.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_mem_S
import Theorems.hex_20.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_isOrth_lact
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_0a.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_meas_S
import Theorems.hex_37.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_muF_lact
import Theorems.hex_0a.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_rmul_mem_S
import Theorems.hex_6c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_Tset_eq
import Theorems.hex_90.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_dens_bound
import Theorems.hex_8a.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_exists_ball
import Theorems.hex_8a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_isOpen_Uc
import Theorems.hex_74.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_isOpen_sat
import Theorems.hex_7c.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_jac_bound
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_meas_Tset
import Theorems.hex_21.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_meas_image
import Theorems.hex_76.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB_split
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.LUB
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.LUB
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (hLU : LUStatement (E := E)) :
    LocalUnfoldBStatement (E := E) := by
  intro r X x0 ho hPD FF hFF x1 hx1
  classical
  obtain ⟨x1', ho', b1, hb1, rfl⟩ := ortho_holds r X x1 hx1
  obtain ⟨D⟩ := ExtFPf.luData_of hLU X x1' ho'
  have := KU.countable_Γ X
  have hM := measInv_holds (E := E)
  obtain ⟨ρ1, hρ1, hball1⟩ := exists_ball X b1 D ho' hb1
  obtain ⟨ρ2, hρ2, hball2⟩ := Metric.isOpen_iff.mp (ExF.isOpen_OmF X x1') 0 (IW.zero_mem_OmF X x1' ho')
  set ρ0 : ℝ := min ρ1 ρ2 / 2 with hρ0def
  have hρ0 : 0 < ρ0 := by positivity
  have hρ01 : ρ0 < ρ1 := by have := min_le_left ρ1 ρ2; linarith
  have hρ02 : ρ0 < ρ2 := by have := min_le_right ρ1 ρ2; linarith
  have hcl : Metric.closedBall (0 : V (nd X)) ρ0 ⊆ Uc X b1 D := fun z hz =>
    hball1 z (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hρ01))
  have hclO : Metric.closedBall (0 : V (nd X)) ρ0 ⊆ OmF X x1' := fun z hz =>
    hball2 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hρ02))
  obtain ⟨Kj, hKj⟩ := jac_bound X b1 D hcl
  obtain ⟨Kd, hKd⟩ := dens_bound X b1 D hcl
  refine ⟨ρ0, hρ0, fun ρ hρ hρle => ?_⟩
  have hbcl : Metric.ball (0 : V (nd X)) ρ ⊆ Metric.closedBall 0 ρ0 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hρle hz)
  have hbU : Metric.ball (0 : V (nd X)) ρ ⊆ Uc X b1 D := hbcl.trans hcl
  have hbO : Metric.ball (0 : V (nd X)) ρ ⊆ OmF X x1' := hbcl.trans hclO
  have hopen := isOpen_sat D ho' hb1 hbO
  refine ⟨hopen, ENNReal.ofReal (max Kd 0 * max Kj 0), ENNReal.ofReal_lt_top, fun G hG hGB hGΓ => ?_⟩
  set x1 := rmul x1' b1 with hx1def
  set T := Tset X x1 ρ with hTdef
  have hT : MeasurableSet T := meas_Tset X b1 D ho' hbU hx1
  have hTeq : T = KU.Sset X x1' (Φ X b1 D '' Metric.ball 0 ρ) := Tset_eq X b1 D hbU
  have hTB : ∀ y b, b ∈ Bor X.Ψ r → (rmul y b ∈ T ↔ y ∈ T) := fun y b hb => by
    rw [hTeq]; exact KU.rmul_mem_S X hb
  have hS : MeasurableSet (KU.Sset X x0 FF) := KU.meas_S X ho hFF.1
  have hcpt0 := (KU.cont_cpt X x0).measurable
  have hcpt1 := (KU.cont_cpt X x1').measurable
  have hae0 : ∀ᵐ z ∂muF X x0, z ∈ OmF X x0 := ExtFPf.ae_OmF (X := X) (x0 := x0)
  set Sat : Set (V (nd X)) := {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z' ∈ Metric.ball (0 : V (nd X)) ρ,
    cpt X x0 z = lact γ (rmul (cpt X x1 z') b)} with hSatdef
  have hSat : MeasurableSet Sat := (hopen.preimage (KU.cont_cpt X x0)).measurableSet

  let H : X.Γ → Frame X.Ψ r → ℝ≥0∞ := fun γ y =>
    (KU.Sset X x0 FF).indicator 1 y * T.indicator 1 (lact γ.1⁻¹ y) * G y
  have hHm : ∀ γ, Measurable (H γ) := fun γ =>
    ((measurable_one.indicator hS).mul ((measurable_one.indicator hT).comp (KU.cont_lact X γ.1⁻¹).measurable)).mul hG
  have hHB : ∀ γ, ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, H γ (rmul x b) = H γ x := by
    intro γ x hx b hb
    have e1 : rmul x b ∈ KU.Sset X x0 FF ↔ x ∈ KU.Sset X x0 FF := KU.rmul_mem_S X hb
    have e2 : lact γ.1⁻¹ (rmul x b) ∈ T ↔ lact γ.1⁻¹ x ∈ T := by rw [KU.lact_rmul']; exact hTB _ _ hb
    simp only [H, Set.indicator_apply, e1, e2, hGB x hx b hb, Pi.one_apply]

  have stepA : ∫⁻ z in FF ∩ Sat, G (cpt X x0 z) ∂muF X x0 ≤ ∫⁻ z, ∑' γ : X.Γ, H γ (cpt X x0 z) ∂muF X x0 := by
    refine le_trans (setLIntegral_mono' (hFF.1.inter hSat) fun z hz => ?_) (setLIntegral_le_lintegral _ _)
    obtain ⟨hzF, γ, hγ, b, hb, z', hz', he⟩ := hz
    have hT1 : lact γ⁻¹ (cpt X x0 z) ∈ T := by
      rw [he, KU.lact_lact, inv_mul_cancel, KU.lact_one]
      exact ⟨⟨z', b⟩, ⟨hz', hb⟩, rfl⟩
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨γ, hγ⟩ : X.Γ))
    simp only [H, Set.indicator_of_mem ((KU.cpt_mem_S X ho z).mpr hzF), Set.indicator_of_mem hT1,
      Pi.one_apply, one_mul]
  have stepB : ∫⁻ z, ∑' γ : X.Γ, H γ (cpt X x0 z) ∂muF X x0 = ∑' γ : X.Γ, ∫⁻ z, H γ (cpt X x0 z) ∂muF X x0 :=
    lintegral_tsum fun γ => ((hHm γ).comp hcpt0).aemeasurable
  have stepC : ∀ γ : X.Γ, ∫⁻ z, H γ (cpt X x0 z) ∂muF X x0 = ∫⁻ z, (KU.Sset X x0 FF).indicator 1
      (lact γ.1 (cpt X x0 z)) * (T.indicator 1 (cpt X x0 z) * G (cpt X x0 z)) ∂muF X x0 := by
    intro γ
    rw [hM r X x0 (lact γ.1 x0) ho (KU.isOrth_lact X γ.2 ho) (H γ) (hHm γ) (hHB γ), KU.muF_lact X γ.2]
    refine lintegral_congr_ae (hae0.mono fun z hz => ?_)
    show H γ (cpt X (lact γ.1 x0) z) = _
    rw [KU.cpt_lact]
    simp only [H, KU.lact_lact, inv_mul_cancel, KU.lact_one, hGΓ γ.1 γ.2 _ hz]
    ring
  have hIm : ∀ γ : X.Γ, Measurable fun z => (KU.Sset X x0 FF).indicator (1 : Frame X.Ψ r → ℝ≥0∞)
      (lact γ.1 (cpt X x0 z)) * (T.indicator 1 (cpt X x0 z) * G (cpt X x0 z)) := fun γ =>
    ((measurable_one.indicator hS).comp ((KU.cont_lact X γ.1).comp (KU.cont_cpt X x0)).measurable).mul
      (((measurable_one.indicator hT).comp hcpt0).mul (hG.comp hcpt0))
  have stepD : ∑' γ : X.Γ, ∫⁻ z, (KU.Sset X x0 FF).indicator 1 (lact γ.1 (cpt X x0 z)) *
      (T.indicator 1 (cpt X x0 z) * G (cpt X x0 z)) ∂muF X x0 ≤
      ∫⁻ z, T.indicator 1 (cpt X x0 z) * G (cpt X x0 z) ∂muF X x0 := by
    rw [← lintegral_tsum fun γ => (hIm γ).aemeasurable]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.tsum_mul_right]
    calc (∑' γ : X.Γ, (KU.Sset X x0 FF).indicator (1 : Frame X.Ψ r → ℝ≥0∞) (lact γ.1 (cpt X x0 z))) *
          (T.indicator 1 (cpt X x0 z) * G (cpt X x0 z))
        ≤ 1 * (T.indicator 1 (cpt X x0 z) * G (cpt X x0 z)) := by
          gcongr; exact FSM.atMostOnce X ho hFF _
      _ = _ := one_mul _
  have hφB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, (fun y => T.indicator (1 : Frame X.Ψ r → ℝ≥0∞) y * G y) (rmul x b) =
      (fun y => T.indicator 1 y * G y) x := by
    intro x hx b hb
    simp only [Set.indicator_apply, hTB x b hb, hGB x hx b hb, Pi.one_apply]
  have stepE : ∫⁻ z, T.indicator 1 (cpt X x0 z) * G (cpt X x0 z) ∂muF X x0 =
      ∫⁻ w, T.indicator 1 (cpt X x1' w) * G (cpt X x1' w) ∂muF X x1' :=
    hM r X x0 x1' ho ho' (fun y => T.indicator 1 y * G y) ((measurable_one.indicator hT).mul hG) hφB
  have hA : MeasurableSet (Φ X b1 D '' Metric.ball 0 ρ) := meas_image X b1 D hbU hx1
  have stepF : ∫⁻ w, T.indicator 1 (cpt X x1' w) * G (cpt X x1' w) ∂muF X x1' =
      ∫⁻ w in Φ X b1 D '' Metric.ball 0 ρ, G (cpt X x1' w) ∂muF X x1' := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun w => ?_
    have e : cpt X x1' w ∈ T ↔ w ∈ Φ X b1 D '' Metric.ball 0 ρ := by rw [hTeq]; exact KU.cpt_mem_S X ho' w
    by_cases hw : w ∈ Φ X b1 D '' Metric.ball 0 ρ
    · rw [Set.indicator_of_mem (e.mpr hw), Set.indicator_of_mem hw, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (fun h => hw (e.mp h)), Set.indicator_of_notMem hw, zero_mul]
  have stepG : ∫⁻ w in Φ X b1 D '' Metric.ball 0 ρ, G (cpt X x1' w) ∂muF X x1' ≤
      ∫⁻ w in Φ X b1 D '' Metric.ball 0 ρ, ENNReal.ofReal (densF X x1' w) * G (cpt X x1' w) := by
    unfold muF
    rw [restrict_withDensity hA]
    refine (lintegral_withDensity_le_lintegral_mul _ (densF_meas X x1') _).trans ?_
    refine lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) (fun w => le_rfl)
  have hder : ∀ z ∈ Metric.ball (0 : V (nd X)) ρ,
      HasFDerivWithinAt (Φ X b1 D) (fderiv ℝ (Φ X b1 D) z) (Metric.ball 0 ρ) z := fun z hz =>
    ((((Φ_diffOn X b1 D) z (hbU hz)).differentiableAt ((isOpen_Uc X b1 D).mem_nhds (hbU hz))).restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt
  have stepH : ∫⁻ w in Φ X b1 D '' Metric.ball 0 ρ, ENNReal.ofReal (densF X x1' w) * G (cpt X x1' w) =
      ∫⁻ z in Metric.ball 0 ρ, ENNReal.ofReal |(fderiv ℝ (Φ X b1 D) z).det| *
        (ENNReal.ofReal (densF X x1' (Φ X b1 D z)) * G (cpt X x1' (Φ X b1 D z))) :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hder
      ((Φ_injOn X b1 D hx1).mono hbU) _
  have stepI : ∫⁻ z in Metric.ball 0 ρ, ENNReal.ofReal |(fderiv ℝ (Φ X b1 D) z).det| *
        (ENNReal.ofReal (densF X x1' (Φ X b1 D z)) * G (cpt X x1' (Φ X b1 D z))) ≤
      ENNReal.ofReal (max Kd 0 * max Kj 0) * ∫⁻ z in Metric.ball 0 ρ, G (cpt X x1 z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    obtain ⟨hΦO, hβ, e⟩ := split X b1 D (hbU hz)
    have hG1 : G (cpt X x1' (Φ X b1 D z)) = G (cpt X x1 z) := by
      rw [e, hGB _ (by exact hΦO) _ hβ]
    rw [hG1, ← mul_assoc]
    gcongr
    rw [ENNReal.ofReal_mul (le_max_right _ _), mul_comm]
    gcongr
    · exact (hKd z (hbcl hz)).trans (le_max_left _ _)
    · exact (hKj z (hbcl hz)).trans (le_max_left _ _)
  calc ∫⁻ z in FF ∩ Sat, G (cpt X x0 z) ∂muF X x0
      ≤ _ := stepA
    _ = _ := stepB
    _ = _ := tsum_congr stepC
    _ ≤ _ := stepD
    _ = _ := stepE
    _ = _ := stepF
    _ ≤ _ := stepG
    _ = _ := stepH
    _ ≤ _ := stepI
end ReciprocityTheory.ChartRestriction.G.AR.Up.LUB
