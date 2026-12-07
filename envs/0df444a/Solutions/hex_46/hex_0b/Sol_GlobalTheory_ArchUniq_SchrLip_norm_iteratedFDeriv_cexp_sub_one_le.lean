-- Prove2me | solution 1 for GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_cexp_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:51.781327+00:00
-- url     : https://prove2.me/submissions/409dfb1a-9826-4f15-8da6-5993049f1496

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_7e.hex_ac.Thm_GlobalTheory_ArchUniq_SchrLip_norm_iteratedFDeriv_cexp_affine
import Theorems.hex_a2.hex_c6.Thm_GlobalTheory_ArchUniq_SchrLip_norm_cexp_sub_one_le_of_re_eq_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Grow_ModGrowth_of_le
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ArchUniq.SchrLip
theorem _root_.solution (L : V →L[ℝ] ℂ) (κ : ℂ) (hre : ∀ x, (L x + κ).re = 0)
    {τ A : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hL : ‖L‖ ≤ τ * A) (hκ : ‖κ‖ ≤ τ * A)
    {m i : ℕ} (hi : i ≤ m) (y : V) :
    ‖iteratedFDeriv ℝ i (fun x => Complex.exp (L x + κ) - 1) y‖ ≤ τ * (A + 1) ^ (m + 1) * (1 + ‖y‖) := by
  have hR : 1 ≤ A + 1 := by linarith
  have hc : ContDiff ℝ ⊤ (fun x => Complex.exp (L x + κ)) := (L.contDiff.add contDiff_const).cexp
  have h1 : ‖Complex.exp (L y + κ)‖ = 1 := by
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [norm_iteratedFDeriv_zero]
    refine (norm_cexp_sub_one_le_of_re_eq_zero _ (hre y)).trans ?_
    calc ‖L y + κ‖ ≤ ‖L‖ * ‖y‖ + ‖κ‖ := (norm_add_le _ _).trans (by gcongr; exact L.le_opNorm y)
      _ ≤ τ * A * ‖y‖ + τ * A := by gcongr
      _ = τ * A * (1 + ‖y‖) := by ring
      _ ≤ τ * (A + 1) ^ (m + 1) * (1 + ‖y‖) := by
        gcongr
        calc A ≤ A + 1 := by linarith
          _ = (A + 1) ^ 1 := (pow_one _).symm
          _ ≤ (A + 1) ^ (m + 1) := pow_le_pow_right₀ hR (by omega)
  · rw [fun_iteratedFDeriv_sub_apply (hc.of_le (by exact_mod_cast le_top)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    refine (norm_iteratedFDeriv_cexp_affine L κ i y).trans ?_
    rw [h1, mul_one]
    calc ‖L‖ ^ i ≤ (τ * A) ^ i := by gcongr
      _ = τ ^ i * A ^ i := mul_pow _ _ _
      _ ≤ τ * (A + 1) ^ (m + 1) * 1 := by
        rw [mul_one]
        gcongr
        · exact pow_le_of_le_one hτ0 hτ1 (by omega)
        · calc A ^ i ≤ (A + 1) ^ i := by gcongr; linarith
            _ ≤ (A + 1) ^ (m + 1) := pow_le_pow_right₀ hR (by omega)
      _ ≤ τ * (A + 1) ^ (m + 1) * (1 + ‖y‖) := by gcongr; linarith [norm_nonneg y]
end GlobalTheory.ArchUniq.SchrLip
