-- Prove2me | solution 1 for GlobalTheory.RawThetaSup.numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:23.02153+00:00
-- url     : https://prove2.me/submissions/3c695b7c-7700-48be-9962-e51f63b2c1a2

import Mathlib
import Definitions.hex_a1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThFamMono
import Definitions.hex_f0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRawThetaSeriesIndexBoundLeSqrt
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMinAtHalfMax
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_b1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWeightSpreadLeExponentNormAdd
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogExpMulLeOfGeneratorSupBound
import Definitions.hex_bc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTotallyComplexExt
import Definitions.hex_8d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPhiHatIndPhi
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8b.hex_c5.Thm_GlobalTheory_log_exp_mul_le_of_generator_sup_bound
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_6e.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_log_exp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.RawThetaSup
namespace GlobalTheory.RawThetaSup
theorem _root_.solution (f r n d N : ℕ) (L κ rd t J p ρ S v : ℝ) (hL : 1 ≤ L) (hf : 1 ≤ f) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hd : (d : ℝ) ≤ κ) (hn : (f : ℝ) * r * n ≤ 2 * κ) (hκ : Real.log κ ≤ 20 * L) (hfr : Real.log (f * r) ≤ L)
    (hrd1 : 1 ≤ rd) (hrd : Real.log rd ≤ 3 * L) (ht : 0 < t) (hJ : 0 ≤ J) (hp0 : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hN : N ≤ (d + 1) ^ (f * r * n)) (hp : p ≤ Real.sqrt N * ρ) (hS0 : 0 < S) (hS : S ≤ 2 * v)
    (hv : v ≤ J * (p * (Real.pi * Real.exp 1 * t * d) ^ ((d : ℝ) / 2) * Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * (f * r : ℕ) * n) * (2 * (f : ℝ) ^ ((3 : ℝ) / 2) * n ^ 2 * rd) / (Real.sqrt Real.pi * (Real.exp L ^ 40)⁻¹)) ^ (f * r * n))) :
    Real.exp (-((d : ℝ) / 2) * Real.log (Real.pi * t)) * S ≤ J * ρ * Real.exp (9000 * ((f : ℝ) * r * L) ^ 2 * κ) := by
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hr.trans hrn
  have hfr1 : (1 : ℝ) ≤ f * r := one_le_mul_of_one_le_of_one_le hf1 hr1
  have hn2 : (n : ℝ) ≤ 2 * κ := (le_mul_of_one_le_left (by linarith) hfr1).trans hn
  have hκ0 : 0 < κ := by linarith
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h1κ : Real.log (1 + κ) ≤ 22 * L := by
    have := Real.log_le_log (by linarith) (show 1 + κ ≤ 3 * κ by linarith)
    rw [Real.log_mul (by norm_num) hκ0.ne'] at this
    linarith
  have hln : Real.log n ≤ 21 * L := by
    have := Real.log_le_log (by linarith) hn2
    rw [Real.log_mul (by norm_num) hκ0.ne'] at this
    linarith
  have hlf : Real.log f ≤ 2 * (21 * L) := by
    have := Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) hr1 : (f : ℝ) ≤ f * r)
    linarith
  have hK : 0 < J * p := by
    rcases (mul_nonneg hJ hp0).eq_or_lt with h | h
    · rw [mul_assoc p, mul_assoc p, ← mul_assoc J, ← h, zero_mul] at hv
      linarith
    · exact h
  have hlam : Real.log (1 / ((Real.exp L ^ 40)⁻¹) ^ 2) ≤ 80 * (21 * L) := by
    rw [inv_pow, one_div, inv_inv, ← pow_mul, Real.log_pow, Real.log_exp]
    push_cast
    linarith
  have key := GlobalTheory.log_exp_mul_le_of_generator_sup_bound f r n d (21 * L) 0 κ rd (Real.exp L ^ 40)⁻¹ t 1 (S / (J * p))
    (v / (J * p)) 1 (by linarith) hf hr hrn hd (by linarith) hln hlf hrd1 (by linarith) (by positivity) hlam ht le_rfl
    zero_le_one (by rw [Real.exp_zero]) zero_le_one (Real.one_le_exp (by positivity)) (by positivity)
    (by rw [← mul_div_assoc]; gcongr) (by
      rw [div_le_iff₀ hK]
      refine hv.trans_eq ?_
      ring)
  rw [Real.log_le_iff_le_exp (by positivity), ← mul_div_assoc, div_le_iff₀ hK] at key
  have hsq : Real.sqrt N ≤ Real.exp (22 * L * κ) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    have a1 : (d : ℝ) + 1 ≤ Real.exp (22 * L) := by
      have := (Real.log_le_iff_le_exp (by linarith)).1 h1κ
      linarith
    calc (N : ℝ) ≤ ((d : ℝ) + 1) ^ (f * r * n) := by exact_mod_cast hN
      _ ≤ Real.exp (22 * L) ^ (f * r * n) := by gcongr
      _ = Real.exp (((f : ℝ) * r * n) * (22 * L)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp (2 * κ * (22 * L)) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hLsq : L ≤ ((f : ℝ) * r * L) ^ 2 := by
    have a1 : L ≤ f * r * L := le_mul_of_one_le_left (by linarith) hfr1
    nlinarith
  calc _ ≤ _ := key
    _ ≤ Real.exp (0 + 10 * (21 * L) * κ + 200 * f * r * n * (21 * L)) * (J * (Real.exp (22 * L * κ) * ρ)) := by
        gcongr
        exact hp.trans (by gcongr)
    _ = J * ρ * Real.exp (10 * (21 * L) * κ + 200 * (f * r * n) * (21 * L) + 22 * L * κ) := by
        rw [Real.exp_add _ (22 * L * κ)]
        have : 0 + 10 * (21 * L) * κ + 200 * f * r * n * (21 * L) = 10 * (21 * L) * κ + 200 * (f * r * n) * (21 * L) := by
          ring
        rw [this]; ring
    _ ≤ _ := by
        gcongr J * ρ * Real.exp ?_
        have a1 : 200 * ((f : ℝ) * r * n) * (21 * L) ≤ 200 * (2 * κ) * (21 * L) := by gcongr
        have a2 : L * κ ≤ ((f : ℝ) * r * L) ^ 2 * κ := by gcongr
        have a3 : 0 ≤ L * κ := by positivity
        nlinarith
end GlobalTheory.RawThetaSup
