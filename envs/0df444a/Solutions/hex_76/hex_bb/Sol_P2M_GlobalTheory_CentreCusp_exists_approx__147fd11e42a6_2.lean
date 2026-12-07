-- Prove2me | solution 2 for P2M_GlobalTheory_CentreCusp_exists_approx__147fd11e42a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:03:32.688755+00:00
-- url     : https://prove2.me/submissions/b3323b7b-929b-499a-8b44-3fab2b03544a

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Definitions.hex_a8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsPhlaBound
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_64.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DivisionWithBasisOfDivision
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
import Theorems.hex_53.hex_51.Thm_P2M_GlobalTheory_CentreCusp_poleSolve__547d5a3a8fe5
import Theorems.hex_56.hex_52.Thm_P2M_GlobalTheory_CentreCusp_lintegral_lt_top__8e1f51b073cb
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_KronMetric_kronMetric
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_MajInv_lact_mem_dom
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_ProperDiscontinuity_lact_one
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_b1.hex_18.Thm_GlobalTheory_Up_IsPole_isInvFn
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_Up_OrbitInterpolation_ae_mem_OmF
import Theorems.hex_5b.hex_86.Thm_GlobalTheory_Up_OrbitInterpolation_exists_ball
import Theorems.hex_46.hex_60.Thm_GlobalTheory_Up_OrbitInterpolation_exists_density
import Theorems.hex_3e.hex_b7.Thm_GlobalTheory_Up_OrbitInterpolation_rpow_le_weight
import Theorems.hex_87.hex_cb.Thm_GlobalTheory_Up_OrbitInterpolation_value_le
import Theorems.hex_eb.hex_5f.Thm_GlobalTheory_Up_isOrth_lact_of_isUStab
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt
import Theorems.hex_23.hex_71.Thm_GlobalTheory_Up_rhX_lact
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_e2.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_orth_mem_dom
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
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
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory.Up GlobalTheory.PoleDbar GlobalTheory.Up.OrbitInterpolation
open GlobalTheory GlobalTheory.CentreCusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CentreCusp
theorem _root_.solution
    (hN : NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E))
    (hExt : ExtFStatement (E := E)) (hMI : MeasInvStatement (E := E)) (hPE : PoleEx (E := E))
    (hPP : PolePoint (E := E)) {r : ℕ} {X : Data E r}
    {G : Subgroup (GL (Fin r) E)} {x0 : Frame X.Ψ r} {la : Wt X.Ψ r} {ρ0 bb m : ℝ}
    (h0 : IsOrth X x0) (hd : 1 ≤ dimX X) (hρ0 : 0 < ρ0) (hG : FreeBall X G x0 ρ0)
    (hla : ∃ A : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ ρ0 → -phla X la (cpt X x0 z) ≤ A)
    (hbb : 0 ≤ bb) (hm : bb + dimX X / ρ0 < m)
    (hcurv : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ)
    {κ : Frame X.Ψ r → ℝ} (hκm : Measurable κ) (hκ1 : ∀ x ∈ X.dom, 0 < κ x ∧ κ x ≤ 1)
    (hκB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, κ (rmul x b) = κ x)
    (hκF : ∀ z ∈ OmF X x0, κ (cpt X x0 z) = kaF X x0 bb z)
    (hloc : ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → κ (cpt X x z) ≤ C * κ x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : V (nd X) → ℂ) (P : Frame X.Ψ r → ℂ), DifferentiableOn ℂ F (OmF X x0) ∧
      InAt X x0 (X.dom.indicator fun x => ENNReal.ofReal (Real.exp (-(phla X la x + 0)))) bb F ∧
      IsBEq X la P ∧ (∀ z ∈ OmF X x0, P (cpt X x0 z) = F z) ∧ ‖P x0 - 1‖ ≤ η ∧
      ∀ g ∈ G, g ≠ 1 → ‖P (lact g x0)‖ ≤ η * Real.sqrt (κ (lact g x0)) := by
  have hd' : (0 : ℝ) < dimX X := by exact_mod_cast hd
  have hq : 0 < (dimX X : ℝ) / ρ0 := div_pos hd' hρ0
  obtain ⟨θ, hθ1, hθ⟩ := exists_between ((one_lt_div hq).2 (by linarith : (dimX X : ℝ) / ρ0 < m - bb))
  rw [lt_div_iff₀ hq] at hθ
  obtain ⟨ε, C, hε, hερ, hψ⟩ := hPE r X G x0 ρ0 θ h0 hρ0 hθ1 hG
  have hla' : ∃ A : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ ε → -phla X la (cpt X x0 z) ≤ A :=
    hla.imp fun A hA z hz h => hA z hz (h.trans hερ.le)
  obtain ⟨χ, M, -, hχ1, hχ0, hχb, hM, hsol⟩ := poleSolve' hMI r X G x0 la (dimX X * θ / ρ0) ε C bb m h0 hla' hε hbb
    (by have : (dimX X : ℝ) * θ / ρ0 = θ * (dimX X / ρ0) := by ring
        linarith) hcurv
  obtain ⟨ρ, A, hρ, hA, hball⟩ := exists_ball X la (half_pos hε) (fun x hx => (hκ1 x hx).1) hloc
  set D : ℝ := Real.exp C * A * M.toReal with hD
  have hD0 : 0 ≤ D := by positivity
  set c : ℝ := η ^ 2 / (D + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcD : c * D ≤ η ^ 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg η]
  obtain ⟨δ0, hδ0, hpt⟩ := hPP r X ρ c hd hρ hc0
  have hδ : 0 < min δ0 1 := lt_min hδ0 one_pos
  obtain ⟨ψ, hψ⟩ := hψ (min δ0 1) hδ (min_le_right _ _)
  obtain ⟨F, hF, hFM⟩ := hsol _ ψ hψ
  have hfin := lintegral_lt_top' hMI h0 hla' hbb hχ0 hχb hψ.2.1 (hFM.trans_lt hM)
  have hka : ∀ z, 0 < kaF X x0 bb z := fun z => Real.exp_pos _
  obtain ⟨P, hP, hPF⟩ := hExt r X x0 h0 la F hF fun K _ _ => by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (lt_of_le_of_lt (lintegral_mono_ae ?_) hfin)
    filter_upwards [ae_mem_OmF X x0] with z hz
    refine ENNReal.ofReal_le_ofReal (le_div_self (by positivity) (hka z) ?_)
    rw [← hκF z hz]; exact (hκ1 _ hz).2

  have hw : ∀ g ∈ G, ∀ z ∈ Metric.ball (0 : V (nd X)) ρ, ∀ s : ℝ, 0 ≤ s →
      ENNReal.ofReal (s * (rhF X (lact g x0) z + min δ0 1) ^ (-(dimX X : ℝ))) ≤
      ENNReal.ofReal (Real.exp C * A * κ (lact g x0)) * ENNReal.ofReal (s *
        Real.exp (-(phla X la (cpt X (lact g x0) z) + ψ (cpt X (lact g x0) z))) /
          κ (cpt X (lact g x0) z)) := by
    intro g hg z hz s hs
    have h1 := isOrth_lact_of_isUStab (hG.isUStab hg) h0
    obtain ⟨hzO, hzr, hzw⟩ := hball _ h1 z (mem_ball_zero_iff.1 hz)
    have h2 := rpow_le_weight h0 hG.2.1 hδ hψ hg hzO (by linarith)
    have hk := (hκ1 _ (IW.orth_mem_dom X _ h1)).1
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ s * (Real.exp C * Real.exp (-ψ (cpt X (lact g x0) z))) := mul_le_mul_of_nonneg_left h2 hs
      _ ≤ s * (Real.exp C * Real.exp (-ψ (cpt X (lact g x0) z))) * (A * κ (lact g x0) *
          (Real.exp (-phla X la (cpt X (lact g x0) z)) / κ (cpt X (lact g x0) z))) :=
        le_mul_of_one_le_right (by positivity) hzw
      _ = _ := by rw [neg_add, Real.exp_add]; ring
  refine ⟨F, P, hF, ?_, hP, hPF, ?_, fun g hg hne => ?_⟩
  · unfold InAt
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfin
    filter_upwards [ae_mem_OmF X x0] with z hz
    have hz' : cpt X x0 z ∈ X.dom := hz
    rw [Set.indicator_of_mem hz', ← ENNReal.ofReal_mul (div_nonneg (by positivity) (hka z).le), add_zero]
    congr 1
    ring
  · have hk := hκ1 _ (IW.orth_mem_dom X _ h0)
    have h1 := hpt x0 h0 _ hδ (min_le_left _ _) (fun z => 1 - F z)
      ((differentiableOn_const _).sub (hF.mono Set.inter_subset_right))
    have h2 := value_le (B := Real.exp C * A * κ x0) hc0.le (by have := hk.1; positivity) hM h1
      (fun z hz => by
        have := hw 1 G.one_mem z hz (‖1 - F z‖ ^ 2) (by positivity)
        obtain ⟨hzO, hzr, -⟩ := hball _ h0 z (mem_ball_zero_iff.1 hz)
        rw [FundSetPf.lact_one, hκF z hzO] at this
        simp only [hχ1 _ hzr, Complex.ofReal_one]
        exact this) hFM
    have h3 : P x0 = F 0 := by
      have := hPF 0 (IW.zero_mem_OmF X x0 h0)
      rwa [IW.cpt_zero] at this
    rw [h3, norm_sub_rev]
    refine abs_le_of_sq_le_sq' ?_ hη.le |>.2
    refine h2.trans (le_trans ?_ hcD)
    calc _ = c * D * κ x0 := by rw [hD]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hk.2
  · have h1 := isOrth_lact_of_isUStab (hG.isUStab hg) h0
    have hk := hκ1 _ (IW.orth_mem_dom X _ h1)
    obtain ⟨-, hW, -⟩ := KronMetric.kronMetric hN r X la ψ (hψ.isInvFn hG.1)
      (fun x hx => (hψ.2.2.1 x hx).1) ⟨0, hψ.2.1⟩
    obtain ⟨φ, hφ, hφM⟩ := exists_density hMI h0 hχ0 hκm hκB hκF hW hP hPF hFM
    have h2 := hpt _ h1 _ hδ (min_le_left _ _) (fun z => P (cpt X (lact g x0) z))
      ((OntoB.hol_comp X _ hP.1).mono Set.inter_subset_right)
    have h3 := value_le (B := Real.exp C * A * κ (lact g x0)) hc0.le (by have := hk.1; positivity) hM h2
      (fun z hz => by
        obtain ⟨hzO, hzr, -⟩ := hball _ h1 z (mem_ball_zero_iff.1 hz)
        have hg' := hG.isUStab (G.inv_mem hg)
        have h4 := hG.2.2 g hg hne _ (MajInv.lact_mem_dom X hg' hzO)
          (by rw [rhX_lact hg', inv_inv, rhX_cpt h1 hzO]; linarith)
        rw [← FundSetPf.lact_mul, mul_inv_cancel, FundSetPf.lact_one] at h4
        rw [hφ _ hzO (by linarith)]
        exact hw g hg z hz _ (by positivity)) (hφM _ h1)
    rw [IW.cpt_zero] at h3
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hk.1.le]
    refine h3.trans ?_
    calc _ = c * D * κ (lact g x0) := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcD hk.1.le
end GlobalTheory.CentreCusp
