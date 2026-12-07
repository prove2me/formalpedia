-- Prove2me | solution 2 for P2M_GlobalTheory_CentreCusp_lintegral_lt_top__8e1f51b073cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:55:30.044576+00:00
-- url     : https://prove2.me/submissions/b06f479d-e466-4302-9a17-d87ed6fc8338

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
import Theorems.hex_aa.hex_07.Thm_GlobalTheory_SublevelFin_muF_sublevel_lt_top
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_Up_OrbitInterpolation_ae_mem_OmF
import Theorems.hex_e4.hex_18.Thm_GlobalTheory_Up_measurable_rhX
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_be.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_cpt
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
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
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
theorem _root_.solution (hMI : MeasInvStatement (E := E)) {r : ℕ} {X : Data E r} {x0 : Frame X.Ψ r}
    (h0 : IsOrth X x0) {la : Wt X.Ψ r} {bb ε : ℝ}
    (hla : ∃ A : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ ε → -phla X la (cpt X x0 z) ≤ A) (hbb : 0 ≤ bb)
    {χ : ℝ → ℝ} (hχ0 : ∀ u, ε ≤ u → χ u = 0) (hχ1 : ∀ u, |χ u| ≤ 1) {ψ : Frame X.Ψ r → ℝ}
    (hψ : ∀ x ∈ X.dom, ψ x ≤ 0) {F : V (nd X) → ℂ}
    (hfin : ∫⁻ z, ENNReal.ofReal (‖(χ (rhF X x0 z) : ℂ) - F z‖ ^ 2 *
        Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z) ∂muF X x0 < ⊤) :
    ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-phla X la (cpt X x0 z)) / kaF X x0 bb z)
      ∂muF X x0 < ⊤ := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ ε → Real.exp (-phla X la (cpt X x0 z)) ≤ K :=
    hla.elim fun A hA => ⟨Real.exp A, fun z hz h => Real.exp_le_exp.2 (hA z hz h)⟩
  set S : Set (Frame X.Ψ r) := {y | rhX X x0 y ≤ ε} with hS
  have hSm : MeasurableSet (cpt X x0 ⁻¹' S) :=
    (OntoB.cd_cpt X x0).continuous.measurable (measurableSet_le (measurable_rhX h0) measurable_const)
  have hSμ : muF X x0 (cpt X x0 ⁻¹' S) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono_ae ?_) (SublevelFin.muF_sublevel_lt_top hMI r X x0 h0 ε)
    filter_upwards [ae_mem_OmF X x0] with z hz h
    have h' : rhX X x0 (cpt X x0 z) ≤ ε := h
    rw [rhX_cpt h0 hz] at h'
    exact h'
  have hae : ∀ᵐ z ∂muF X x0,
      ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-phla X la (cpt X x0 z)) / kaF X x0 bb z) ≤
      (cpt X x0 ⁻¹' S).indicator (fun _ => ENNReal.ofReal (2 * (K * Real.exp (bb * ε)))) z +
        ENNReal.ofReal 2 * ENNReal.ofReal (‖(χ (rhF X x0 z) : ℂ) - F z‖ ^ 2 *
          Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z) := by
    filter_upwards [ae_mem_OmF X x0] with z hz
    have hk : 0 < kaF X x0 bb z := Real.exp_pos _
    set w := Real.exp (-phla X la (cpt X x0 z)) / kaF X x0 bb z with hw
    set w' := Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z with hw'
    have hw0 : 0 < w := div_pos (Real.exp_pos _) hk
    have hww : w ≤ w' := div_le_div_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith [hψ _ hz])) hk.le
    set c : ℂ := (χ (rhF X x0 z) : ℂ) with hc
    have h1 : ENNReal.ofReal (2 * (‖c‖ ^ 2 * w)) ≤
        (cpt X x0 ⁻¹' S).indicator (fun _ => ENNReal.ofReal (2 * (K * Real.exp (bb * ε)))) z := by
      by_cases hzS : rhF X x0 z ≤ ε
      · have hm : z ∈ cpt X x0 ⁻¹' S := by
          show rhX X x0 (cpt X x0 z) ≤ ε
          rwa [rhX_cpt h0 hz]
        rw [Set.indicator_of_mem hm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le)
        have c1 : ‖c‖ ^ 2 ≤ 1 := by
          rw [hc, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hχ1 _)
        refine (mul_le_of_le_one_left hw0.le c1).trans ?_
        rw [hw, div_eq_mul_inv, kaF, ← Real.exp_neg]
        refine mul_le_mul (hK z hz hzS) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          ((Real.exp_pos _).le.trans (hK z hz hzS))
        nlinarith [mul_le_mul_of_nonneg_left hzS hbb]
      · simp [hc, hχ0 _ (not_le.1 hzS).le]
    have h3 : ‖F z‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 + 2 * ‖c - F z‖ ^ 2 := by
      have : ‖F z‖ ≤ ‖c‖ + ‖c - F z‖ := by simpa using norm_sub_le c (c - F z)
      nlinarith [norm_nonneg (F z), norm_nonneg c, norm_nonneg (c - F z), sq_nonneg (‖c‖ - ‖c - F z‖)]
    rw [← ENNReal.ofReal_mul two_pos.le, mul_div_assoc, mul_div_assoc, ← hw, ← hw']
    refine le_trans ?_ (add_le_add_left h1 _)
    have hw1 : 0 < w' := hw0.trans_le hww
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add (by positivity) (by positivity)).le
    nlinarith [mul_le_mul_of_nonneg_right h3 hw0.le,
      mul_le_mul_of_nonneg_left hww (sq_nonneg ‖c - F z‖)]
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_add_left (measurable_const.indicator hSm), lintegral_indicator_const hSm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSμ,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
end GlobalTheory.CentreCusp
