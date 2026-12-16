-- Prove2me | solution 1 for GlobalTheory.CovTop.WtRun.numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:25:37.414686+00:00
-- url     : https://prove2.me/submissions/91b17418-622a-4f1b-a9f3-efad3b3736a0

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_dc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoversOfLifts
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParamCoeffSumLeAtIndex
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtRun
namespace GlobalTheory.CovTop.WtRun
theorem _root_.solution {f r Lr PP T Dd c0 kp b : ℝ} (hf : 8 ≤ f) (hr : 2 ≤ r) (hL : 10 ≤ Lr) (hPP : (f * r * Lr) ^ 12 ≤ PP)
    (hT : PP ^ 2 ≤ T) (hDd1 : 1 ≤ Dd) (hDd : Dd ≤ f * r ^ 2) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 22 * f ^ 2 * r ^ 4)
    (hb : b ≤ PP * kp) (hrows : PP * T * Dd ^ 2 * Lr ≤ b) :
    (r + 1) * kp + f * (r * (2 * |c0| + 3 * r + 4 * r * (T + Dd + 1))) ≤ (f * r * Lr) ^ 2 * kp := by
  have hf1 : 1 ≤ f := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hL1 : 1 ≤ Lr := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hL0 : 0 ≤ Lr := by linarith
  have hfL : 80 ≤ f * Lr := by nlinarith
  have hfL1 : 1 ≤ f * Lr := by linarith
  have hrZ : r ≤ f * r * Lr := by
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * (f * Lr) := mul_le_mul_of_nonneg_left hfL1 hr0
      _ = f * r * Lr := by ring
  have hZ2 : 160 ≤ f * r * Lr := by
    have : 2 * (f * Lr) ≤ r * (f * Lr) := mul_le_mul_of_nonneg_right hr (by linarith)
    have e : r * (f * Lr) = f * r * Lr := by ring
    linarith
  set Z := f * r * Lr with hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hZ4 : 22 * Z ^ 4 ≤ Z ^ 12 := by
    have h8 : (22 : ℝ) ≤ Z ^ 8 := by
      have : (160 : ℝ) ^ 8 ≤ Z ^ 8 := pow_le_pow_left₀ (by norm_num) hZ2 8
      have : (22 : ℝ) ≤ 160 ^ 8 := by norm_num
      linarith
    have e : Z ^ 12 = Z ^ 4 * Z ^ 8 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h8 (pow_nonneg hZ0 4)
    linarith
  have hfr4 : f ^ 2 * r ^ 4 ≤ Z ^ 4 := by
    have h1 : f ^ 2 ≤ f ^ 4 * Lr ^ 4 := by
      have a : f ^ 2 ≤ f ^ 4 := pow_le_pow_right₀ hf1 (by norm_num)
      have b' : f ^ 4 ≤ f ^ 4 * Lr ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
      linarith
    calc f ^ 2 * r ^ 4 ≤ (f ^ 4 * Lr ^ 4) * r ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Z ^ 4 := by rw [hZ]; ring
  have hPP1 : 1 ≤ PP := le_trans (one_le_pow₀ hZ1) hPP
  have hPPT : PP ≤ T := le_trans (le_self_pow₀ hPP1 (by norm_num)) hT
  have hT1 : 1 ≤ T := hPP1.trans hPPT
  have hT0 : 0 ≤ T := by linarith
  have hc0T : c0 ≤ T := by linarith
  have hDdT : Dd ≤ T := by
    have h1 : f * r ^ 2 ≤ Z ^ 2 := by
      have hfl : 1 ≤ f * Lr ^ 2 := by
        have : 1 ≤ Lr ^ 2 := one_le_pow₀ hL1
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ f * Lr ^ 2 := mul_le_mul hf1 this (by norm_num) hf0
      have : f ≤ f ^ 2 * Lr ^ 2 := by
        calc f = f * 1 := (mul_one f).symm
          _ ≤ f * (f * Lr ^ 2) := mul_le_mul_of_nonneg_left hfl hf0
          _ = f ^ 2 * Lr ^ 2 := by ring
      calc f * r ^ 2 ≤ (f ^ 2 * Lr ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = Z ^ 2 := by rw [hZ]; ring
    have : Z ^ 2 ≤ Z ^ 12 := pow_le_pow_right₀ hZ1 (by norm_num)
    linarith
  have hrT : r ≤ T := by
    have : Z ≤ Z ^ 12 := le_self_pow₀ hZ1 (by norm_num)
    linarith
  have hK : 2 * |c0| + 3 * r + 4 * r * (T + Dd + 1) ≤ 17 * r * T := by
    rw [abs_of_nonneg hc0]
    have q1 : r * Dd ≤ r * T := mul_le_mul_of_nonneg_left hDdT hr0
    have q2 : r * 1 ≤ r * T := mul_le_mul_of_nonneg_left hT1 hr0
    have q3 : 1 * T ≤ r * T := mul_le_mul_of_nonneg_right hr1 hT0
    have e1 : 4 * r * (T + Dd + 1) = 4 * (r * T) + 4 * (r * Dd) + 4 * (r * 1) := by ring
    have e2 : 17 * r * T = 17 * (r * T) := by ring
    rw [e1, e2]
    linarith
  have hTk : T * Lr ≤ kp := by
    have hPP0 : 0 < PP := by linarith
    have h1 : PP * (T * Dd ^ 2 * Lr) ≤ PP * kp := by
      have e : PP * (T * Dd ^ 2 * Lr) = PP * T * Dd ^ 2 * Lr := by ring
      linarith
    have h2 : T * Dd ^ 2 * Lr ≤ kp := le_of_mul_le_mul_left h1 hPP0
    have h3 : T * Lr ≤ T * Dd ^ 2 * Lr := by
      have : 1 ≤ Dd ^ 2 := one_le_pow₀ hDd1
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hT0 hL0)
      have e : T * Lr * Dd ^ 2 = T * Dd ^ 2 * Lr := by ring
      linarith
    linarith
  have hkp : 0 ≤ kp := le_trans (mul_nonneg hT0 hL0) hTk
  have hA : (r + 1) * kp ≤ Z ^ 2 / 2 * kp := by
    apply mul_le_mul_of_nonneg_right _ hkp
    have : 160 * Z ≤ Z * Z := mul_le_mul_of_nonneg_right hZ2 hZ0
    have e : Z ^ 2 = Z * Z := sq Z
    linarith
  have hB : f * (r * (2 * |c0| + 3 * r + 4 * r * (T + Dd + 1))) ≤ Z ^ 2 / 2 * kp := by
    have h1 : f * (r * (2 * |c0| + 3 * r + 4 * r * (T + Dd + 1))) ≤ f * (r * (17 * r * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hr0) hf0
    have h2 : f * (r * (17 * r * T)) ≤ Z ^ 2 / 2 * kp := by
      have e : Z ^ 2 / 2 * kp = f * (r * (r * (f * Lr * Lr * kp / 2))) := by rw [hZ]; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hf0
      apply mul_le_mul_of_nonneg_left _ hr0
      have : 17 * T ≤ f * Lr * Lr * kp / 2 := by
        have hfl : 800 ≤ f * Lr * Lr := by
          have := mul_le_mul hfL hL (by norm_num) (by linarith)
          linarith
        have hk10 : 10 * T ≤ kp := by
          have := mul_le_mul_of_nonneg_left hL hT0
          linarith
        have h3 : 800 * kp ≤ f * Lr * Lr * kp := mul_le_mul_of_nonneg_right hfl hkp
        linarith
      calc 17 * r * T = r * (17 * T) := by ring
        _ ≤ r * (f * Lr * Lr * kp / 2) := mul_le_mul_of_nonneg_left this hr0
    exact h1.trans h2
  have : Z ^ 2 / 2 * kp + Z ^ 2 / 2 * kp = Z ^ 2 * kp := by ring
  linarith
end GlobalTheory.CovTop.WtRun
