-- Prove2me | solution 1 for GlobalTheory.ShFam.BdArc.tendsto_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:02:28.403609+00:00
-- url     : https://prove2.me/submissions/77bcdeb4-6f5f-4740-95a8-0e409311688d

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_77.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRulBC
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteDimensionalOfLeHolSub
import Definitions.hex_f9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspPnormLeExpNegOfIsIsoStatement
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitLiftOfArcStatement
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitUnipotentOrderTwoStatement
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomainStatement
import Definitions.hex_31.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryArcLiftNotConvergesSymmetricDomainStatement
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameOrbitIsotropicVectorShortStatement
import Definitions.hex_70.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArcLiftPeriodsTendstoSpanStatement
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbitStatement
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnThetaPtNatural
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogBoundedNorm
import Definitions.hex_a1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeromorphicGermVanishesOfPeriodicExpModulusStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionInvariantFrameFunction
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimitStatement
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlagStatement
import Definitions.hex_a6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramePointEigenframeStatement
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpenStatement
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_ShFam_BdArc_tendsto_pow_mul_exp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_39.hex_2b.Thm_GlobalTheory_T_pnorm_le_exp_neg_of_mem_SS_of_isIso
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ShFam.BdArc
theorem _root_.solution {N : ℕ} {X : Data E N} {T : ℝ} {x : ℂ → Frame X.Ψ N} {la : Wt X.Ψ N} {P : Frame X.Ψ N → ℂ}
    (hP : P ∈ X.SS la) (hd : ∀ w : ℂ, T < w.im → x w ∈ X.dom) {ξ : Fin N → E} {c' : ℝ} (hξ : X.IsIso ξ) (hc' : 0 < c')
    (ht : ∀ w : ℂ, T + 1 < w.im → ∀ τ, c' * (w.im - T) ≤ X.tt ξ (x w) τ) {C' : ℝ} {B : ℕ}
    (hn : ∀ᶠ w in imTop, 0 < X.nfac la (x w) ∧ (X.nfac la (x w))⁻¹ ≤ C' * w.im ^ B) :
    Tendsto (fun w => P (x w)) imTop (𝓝 0) := by
  obtain ⟨C, c, hc, hC⟩ := GlobalTheory.T.pnorm_le_exp_neg_of_mem_SS_of_isIso E N X la P ξ hP hξ
  refine squeeze_zero_norm' ?_ (tendsto_pow_mul_exp C C' c c' T B hc hc')
  have he : ∀ᶠ w in imTop, T + 1 + 1 / c' < w.im :=
    (tendsto_comap (f := Complex.im)).eventually (eventually_gt_atTop _)
  filter_upwards [hn, he] with w h1 h2
  have h0 : 0 < 1 / c' := by positivity
  have h3 : 1 ≤ c' * (w.im - T) := by
    have : 1 / c' ≤ w.im - T := by linarith
    rwa [div_le_iff₀' hc'] at this
  have h4 := hC (x w) (hd w (by linarith)) _ h3 (ht w (by linarith))
  have h5 : ‖P (x w)‖ = X.pnorm la P (x w) * (X.nfac la (x w))⁻¹ := by
    show _ = ‖P (x w)‖ * X.nfac la (x w) * _
    rw [mul_assoc, mul_inv_cancel₀ h1.1.ne', mul_one]
  have h6 : 0 ≤ X.pnorm la P (x w) := mul_nonneg (norm_nonneg _) h1.1.le
  rw [h5]
  exact mul_le_mul h4 h1.2 (inv_nonneg.2 h1.1.le) (h6.trans h4)
end GlobalTheory.ShFam.BdArc
