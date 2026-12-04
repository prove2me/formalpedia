-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.ball_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:51:32.878366+00:00
-- url     : https://prove2.me/submissions/fa2550f3-4460-40c0-bed6-d18a981845dc

import Definitions.hex_a7.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfB
import Definitions.hex_a0.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigCellPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_34.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfC
import Theorems.hex_56.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_s_not_ev_zero
import Theorems.hex_a3.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_T_ge_n
import Theorems.hex_65.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_exp_neg_PsK
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_76.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_WSk_eq_exp
import Theorems.hex_c4.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_s_diffOn
import Theorems.hex_35.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sumSq_cdAt
import Theorems.hex_fa.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sums_pos
import Theorems.hex_1a.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sumw_pos
import Theorems.hex_cf.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_w_diffOn
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Metric
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution {Xa : ArchInM X} (Fl : FlatM X Xa) (g : Frame X.Ψ r → ℂ) (j : Fin Fl.δ)
    {ρV ρ : ℝ} (hρ : 0 < ρ) (hρV : ρ ≤ ρV)
    (hV : ∫⁻ z in ball (0 : V (nd X)) ρV, ENNReal.ofReal (‖g (cpt X (Fl.xs j) z)‖ ^ 2 *
      (∑ k, ‖Fl.s k (cpt X (Fl.xs j) z)‖ ^ 2) ^ (-(((Xa.T - nd X : ℕ) : ℝ) + (nd X : ℝ) - 1 / 2))) < ⊤)
    (hsub : closedBall (0 : V (nd X)) ρ ⊆ OmF X (Fl.xs j)) :
    ∫⁻ z in ball (0 : V (nd X)) ρ, Gf Xa Fl g (cpt X (Fl.xs j) z) < ⊤ := by
  set c := cpt X (Fl.xs j) with hc
  have hex : ((Xa.T - nd X : ℕ) : ℝ) + (nd X : ℝ) - 1 / 2 = (Xa.T : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (T_ge_n Xa)]; ring
  rw [hex] at hV
  obtain ⟨k, hk⟩ := s_not_ev_zero Fl j
  have hbO : ball (0 : V (nd X)) ρ ⊆ OmF X (Fl.xs j) := ball_subset_closedBall.trans hsub
  have hF : DifferentiableOn ℂ (fun z => Fl.s k (c z)) (ball (0 : V (nd X)) ρ) :=
    (IW.comp_cpt_diffOn X (s_diffOn Fl k) (Fl.xs j)).mono hbO
  have hnull := HE.zeros_null isOpen_ball hF
    (HE.hgn_of isOpen_ball (convex_ball _ _).isPreconnected hF (mem_ball_self hρ) hk)

  have hQc : ContinuousOn (fun z => Real.exp (-phla X Xa.Fp (c z)) *
      (∑ k, Complex.normSq (Xa.w k (c z))) ^ (-(1 / 2 : ℝ))) (closedBall (0 : V (nd X)) ρ) := by
    intro z hz
    have hzO := hsub hz
    have h1 := (IW.phla_cpt_cdAt X (Fl.xs j) hzO Xa.Fp).continuousAt
    have h2 := (sumSq_cdAt (ExF.isOpen_OmF X (Fl.xs j))
      (fun k => IW.comp_cpt_diffOn X (w_diffOn Xa k) (Fl.xs j)) hzO).continuousAt
    exact ((h1.neg.rexp).mul (h2.rpow_const (Or.inl (sumw_pos Xa hzO).ne'))).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V (nd X)) ρ).exists_bound_of_continuousOn hQc
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (mem_closedBall_self hρ.le))
  have hae : ∀ᵐ z ∂(volume.restrict (ball (0 : V (nd X)) ρ)), Gf Xa Fl g (c z) ≤
      ENNReal.ofReal C * ENNReal.ofReal (‖g (c z)‖ ^ 2 *
        (∑ k, ‖Fl.s k (c z)‖ ^ 2) ^ (-((Xa.T : ℝ) - 1 / 2))) := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzb
    have hFz : Fl.s k (c z) ≠ 0 := fun h => hz ⟨hzb, h⟩
    have hzO := hbO hzb
    have hSp := sums_pos Fl hFz
    have hQ := hC z (ball_subset_closedBall hzb)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) _))] at hQ
    unfold Gf
    rw [WSk_eq_exp Xa Fl hzO hSp, exp_neg_PsK Xa Fl hzO hSp, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul hC0]
    apply ENNReal.ofReal_le_ofReal
    simp only [Complex.sq_norm]
    have hA : 0 ≤ Complex.normSq (g (c z)) * (∑ k, Complex.normSq (Fl.s k (c z))) ^ (-((Xa.T : ℝ) - 1 / 2)) :=
      mul_nonneg (Complex.normSq_nonneg _) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) _)
    calc Complex.normSq (g (c z)) * (Real.exp (-phla X Xa.Fp (c z)) * (∑ k, Complex.normSq (Xa.w k (c z))) ^ (-(1 / 2 : ℝ)) *
          (∑ k, Complex.normSq (Fl.s k (c z))) ^ (-((Xa.T : ℝ) - 1 / 2)))
        = (Real.exp (-phla X Xa.Fp (c z)) * (∑ k, Complex.normSq (Xa.w k (c z))) ^ (-(1 / 2 : ℝ))) *
          (Complex.normSq (g (c z)) * (∑ k, Complex.normSq (Fl.s k (c z))) ^ (-((Xa.T : ℝ) - 1 / 2))) := by ring
      _ ≤ C * (Complex.normSq (g (c z)) * (∑ k, Complex.normSq (Fl.s k (c z))) ^ (-((Xa.T : ℝ) - 1 / 2))) :=
        mul_le_mul_of_nonneg_right hQ hA
  calc ∫⁻ z in ball (0 : V (nd X)) ρ, Gf Xa Fl g (c z)
      ≤ ∫⁻ z in ball (0 : V (nd X)) ρ, ENNReal.ofReal C * ENNReal.ofReal (‖g (c z)‖ ^ 2 *
        (∑ k, ‖Fl.s k (c z)‖ ^ 2) ^ (-((Xa.T : ℝ) - 1 / 2))) := lintegral_mono_ae hae
    _ = ENNReal.ofReal C * ∫⁻ z in ball (0 : V (nd X)) ρ, ENNReal.ofReal (‖g (c z)‖ ^ 2 *
        (∑ k, ‖Fl.s k (c z)‖ ^ 2) ^ (-((Xa.T : ℝ) - 1 / 2))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ∫⁻ z in ball (0 : V (nd X)) ρV, ENNReal.ofReal (‖g (c z)‖ ^ 2 *
        (∑ k, ‖Fl.s k (c z)‖ ^ 2) ^ (-((Xa.T : ℝ) - 1 / 2))) :=
        mul_le_mul' le_rfl (lintegral_mono_set (ball_subset_ball hρV))
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
