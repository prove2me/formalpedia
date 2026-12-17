-- Prove2me | solution 1 for GlobalTheory.CovHt.ShortPf.budget_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:11:53.402376+00:00
-- url     : https://prove2.me/submissions/fff842ee-6828-429e-8b51-3c4261e9f226

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_06.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatConstantAbsLeNineExplicitStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeLogFormAbsLe
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundStatement
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortOfInputs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_0b.hex_9f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b4
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b5
import Theorems.hex_2b.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b6
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.ShortPf
namespace GlobalTheory.CovHt.ShortPf
theorem _root_.solution {f r l b PP T d ρ s : ℝ} (hf : 1 ≤ f) (hr : 1 ≤ r) (hl : 1 ≤ l) (hP : (f * r * l) ^ 12 ≤ PP)
    (hd : 1 ≤ d) (hT : d ^ 2 * PP ≤ T) (hTb : T ≤ b) (hρ : 0 ≤ ρ) (hρ1 : d * ρ * PP ≤ 6 * r ^ 2) (hs : 0 ≤ s)
    (hs1 : T * s ≤ 8 * f * r * b) :
    ((f * r * l) ^ 3 * s + (f * r * l) ^ 5) * (6 * d + 10 + T * (7 * (d ^ 2 / T + d * ρ) + 2 * ρ)) ≤ 693 * (f * b) := by
  have hrZ : r ≤ f * r * l := by
    calc r = 1 * r * 1 := by ring
      _ ≤ _ := by gcongr
  generalize f * r * l = Z at *
  have hZ : 1 ≤ Z := hr.trans hrZ
  have h7 : Z ^ 7 ≤ PP := (pow_le_pow_right₀ hZ (by norm_num)).trans hP
  have hP0 : 0 < PP := lt_of_lt_of_le (by positivity) h7
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hb0 : 0 < b := hT0.trans_le hTb
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have e : T * (7 * (d ^ 2 / T + d * ρ) + 2 * ρ) = 7 * d ^ 2 + 7 * T * (d * ρ) + 2 * T * ρ := by field_simp
  have hF : (6 * d + 10 + T * (7 * (d ^ 2 / T + d * ρ) + 2 * ρ)) * PP ≤ 77 * (r ^ 2 * T) := by
    rw [e]
    have a1 : d ≤ d ^ 2 := le_self_pow₀ hd (by norm_num)
    have a2 : ρ ≤ d * ρ := le_mul_of_one_le_left hρ hd
    have a3 : 6 * d + 10 + (7 * d ^ 2 + 7 * T * (d * ρ) + 2 * T * ρ) ≤ 23 * d ^ 2 + 9 * T * (d * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_left a2 hT0.le]
    have a4 := mul_le_mul_of_nonneg_right a3 hP0.le
    have a5 := mul_le_mul_of_nonneg_left hρ1 hT0.le
    have a6 : T ≤ r ^ 2 * T := le_mul_of_one_le_left hT0.le hr2
    nlinarith
  generalize 6 * d + 10 + T * (7 * (d ^ 2 / T + d * ρ) + 2 * ρ) = F at hF ⊢
  refine le_of_mul_le_mul_right ?_ hP0
  have b1 : (Z ^ 3 * s + Z ^ 5) * (F * PP) ≤ (Z ^ 3 * s + Z ^ 5) * (77 * (r ^ 2 * T)) :=
    mul_le_mul_of_nonneg_left hF (by positivity)
  have b2 : Z ^ 3 * r ^ 2 * (T * s) ≤ Z ^ 3 * r ^ 2 * (8 * f * r * b) := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have b3 : Z ^ 3 * r ^ 3 ≤ PP := by
    calc Z ^ 3 * r ^ 3 ≤ Z ^ 3 * Z ^ 4 :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hrZ 3).trans (pow_le_pow_right₀ hZ (by norm_num)))
            (by positivity)
      _ = Z ^ 7 := by ring
      _ ≤ _ := h7
  have b4 : Z ^ 5 * r ^ 2 ≤ PP := by
    calc Z ^ 5 * r ^ 2 ≤ Z ^ 5 * Z ^ 2 := by gcongr
      _ = Z ^ 7 := by ring
      _ ≤ _ := h7
  have b5 : Z ^ 3 * r ^ 3 * (f * b) ≤ PP * (f * b) := mul_le_mul_of_nonneg_right b3 (by positivity)
  have b6 : Z ^ 5 * r ^ 2 * T ≤ PP * (f * b) :=
    mul_le_mul b4 (hTb.trans (le_mul_of_one_le_left hb0.le hf)) hT0.le hP0.le
  nlinarith
end GlobalTheory.CovHt.ShortPf
