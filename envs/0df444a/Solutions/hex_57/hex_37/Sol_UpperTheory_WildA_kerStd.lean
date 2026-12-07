-- Prove2me | solution 1 for UpperTheory.WildA.kerStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:29.6207+00:00
-- url     : https://prove2.me/submissions/d1e8b047-a44c-4408-9013-0fcce9b5cfea

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VwNatCastNonneg
import Definitions.hex_53.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetKapIff
import Definitions.hex_b4.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_TabBd
import Definitions.hex_81.hex_20.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_JetOpMulTab
import Definitions.hex_0f.hex_04.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_JetInt
import Definitions.hex_59.hex_56.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_BdLoss
import Definitions.hex_ba.hex_13.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_KerStd
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_87.hex_9d.Thm_Formalism_L2_Th1_F_Universal_IsU_sum
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_60.hex_4d.Thm_Formalism_MainNotions_GL3r7_IntAt_mono
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_EvenTheta_BddSer_mul
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_EvenTheta_IntSer_mul
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_FunObj_wtOK_of_defPair
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_e1.hex_b4.Thm_GlobalTheory_NormSum_KernelAt_Bd_mul
import Theorems.hex_7c.hex_06.Thm_GlobalTheory_NormSum_KernelAt_Cmb_sum
import Theorems.hex_52.hex_12.Thm_GlobalTheory_NormSum_Term_Bd_intCast
import Theorems.hex_e8.hex_85.Thm_GlobalTheory_NormSum_Term_Bd_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_NormSum_Term_Bd_zero
import Theorems.hex_4c.hex_d2.Thm_GlobalTheory_NormSum_conj_bound
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_ProductJets_AlgLe_mul
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_ProductJets_AlgLe_sum
import Theorems.hex_7e.hex_a6.Thm_GlobalTheory_ProductJets_AlgLe_zero
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_RowTest_NumbersIn_mono
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_b5.hex_c8.Thm_GlobalTheory_Square_IsAwayUnit_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_0f.hex_73.Thm_GlobalTheory_SumSize_LossLe_mono
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_32.hex_12.Thm_PI_ExpIntWProof_Key_Fx_mul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_ff.hex_d0.Thm_UpperTheory_WildA_bdLoss
import Theorems.hex_6f.hex_7d.Thm_UpperTheory_WildA_jetInt
import Theorems.hex_dd.hex_5f.Thm_UpperTheory_WildA_kkTab
import Theorems.hex_4c.hex_4a.Thm_UpperTheory_WildA_tabBd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace UpperTheory.WildA
theorem _root_.solution :
    ∀ (D : D7) (large₂ : SizeData₂ D) (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 T : Type) (A : FamIn D.what₂.LL Γ Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), HidaSetting large₂ R F →
      ∀ (ch : Choice R), GlobalTheory.NormSum.Inp D → DictAt ch → ∀ (S : Finset ℕ) (δ : ℕ → ℝ), GlobalTheory.NormSum.Letters D S δ →
      ∀ (t : T) (p : GlobalTheory.ChiGrid.Pair T), DefPair D.R.m p → ∀ (k : ℕ) (d : FinDatum ch.G t p), 0 < k → IsCosetDatum k d → d.z = 1 →
      d.P = locPl ch.G t → ∀ (x : FinPt ch.G p.small) (y : FinPt ch.G p.big), ch.S.Z.IsRatAt d x y →
      ∀ (w : PlL D) (l : ℕ), l.Prime → (l : 𝓞 D.what₂.LL) ∈ w.asIdeal → (l ∣ k → GlobalTheory.NormSum.SplitIn D l) →
      Formalism.MainNotions.TaylorLogMetric.EqAt D l (latAt ch.S.toGridChoice p.small x) (Formalism.MainNotions.StandardLatticesGL3.stdL D _) →
      Formalism.MainNotions.TaylorLogMetric.EqAt D l (latAt ch.S.toGridChoice p.big y) (Formalism.MainNotions.StandardLatticesGL3.stdL D _) → ∀ (b : ℝ) i j,
        LossLe w ((bVV ℂ (wt ch.G p.big)).repr (ch.S.Z.kkMap 1 d x y (bVV ℂ (wt ch.G p.small) j)) i)
          ((vw w ((l : ℕ) : D.what₂.LL) : ℝ) * GlobalTheory.SumSize.TopInt.kerLoss ch.G δ 1 b p.small p.big l (padicValNat l k)) := by
  intro D large₂ Γ _ _ Pl0 T A Ks _ _ _ R F hS ch hI hD S δ hL t p hp k d hk hc hz hP x y hR w l hl hw hsp hx hy b i j
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨Ls, Lt, κ, n, r, s, hLs, hLt, hκ, hs, hr, -, hq, htab⟩ := hD t p hp k d hk hc hz hP x y
  obtain ⟨hEs, hEt, hκ1⟩ := hq l hx hy
  have hcc : D.host.ccK = ⊤ := hS.size.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hkk := UpperTheory.WildA.kkTab ch.S.Z hp d x y _ htab
  obtain ⟨c, hcJ⟩ := UpperTheory.WildA.jetInt _ _ _ (wtOK_of_defPair ch.G p hp).2 j i
  have hB := UpperTheory.WildA.tabBd D hI S δ hL D.host.ccK hcc ch.S.Z.δ ch.S.Z.t0 ch.S.Z.crv ch.S.Z.4 _ _ (ch.S.Z.e0 p)
    (ch.S.Z.e0_is p hp) Ls Lt hLs hLt l hEs hEt k hk hsp κ n _ r s hκ hκ1 hs hr
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.one_le
  have hopp : ∀ (z : ℂ) (C : ℝ), (∀ lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[l], GlobalTheory.NormSum.Term.Bd lam C z) →
      ∀ lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[l], GlobalTheory.NormSum.Term.Bd lam C (opp p z) := by
    intro z C h lam
    have hcj : GlobalTheory.NormSum.Term.Bd lam C ((starRingEnd ℂ) z) :=
      ⟨(GlobalTheory.NormSum.conjQbar ⟨z, (h lam).1⟩).2, GlobalTheory.NormSum.conj_bound (h lam).1 (fun lam => (h lam).2) lam⟩
    cases p
    all_goals first | exact h lam | exact hcj
  have hrk : ((ch.G.pS p).rank : ℝ) * (ch.G.pT p).rank = ((ch.G.V p.small).rank : ℝ) * (ch.G.V p.big).rank := by
    cases p
    all_goals first | rfl | exact mul_comm _ _
  refine UpperTheory.WildA.bdLoss D w l hw _ _ ?_ fun lam => ?_
  · have := hR i j
    rwa [Normal.kkIn, LinearMap.toMatrix_apply] at this
  · rw [hkk, hcJ, Finsupp.sum]
    refine GlobalTheory.NormSum.Term.Bd.sum (by positivity) _ _ fun m _ => ?_
    rw [← one_mul ((l : ℝ) ^ _)]
    refine (GlobalTheory.NormSum.Term.Bd.intCast _).mul ?_
    split_ifs with hm
    · refine (hopp _ _ (fun lam => hB lam _) lam).mono (Real.rpow_le_rpow_of_exponent_le hl1 ?_)
      rw [Finsupp.degree_mapDomain, hm]
      unfold GlobalTheory.SumSize.TopInt.kerLoss
      have h0 := hL.2.1 l
      have h2 : 0 ≤ (if (l : ℝ) ≤ 1 * b then Real.logb l (1 * b) else 0) := by
        split_ifs with h
        · exact Real.logb_nonneg (by exact_mod_cast hl.one_lt) (hl1.trans h)
        · exact le_rfl
      have h3 : (0 : ℝ) ≤ (if l = D.host.d then 1 else 0) := by split_ifs <;> norm_num
      have h4 : (if l = D.host.d then (1 : ℝ) / 4 else 0) ≤ (if l = D.host.d then 1 else 0) := by split_ifs <;> norm_num
      have h5 : ((D.R.f * (ch.G.pS p).rank * (ch.G.pT p).rank : ℕ) : ℝ) =
          (D.R.f : ℝ) * (ch.G.V p.small).rank * (ch.G.V p.big).rank := by
        push_cast
        rw [mul_assoc, mul_assoc, hrk]
      rw [h5, add_mul]
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
      · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · exact GlobalTheory.NormSum.Term.Bd.zero (by positivity)
end UpperTheory.WildA
