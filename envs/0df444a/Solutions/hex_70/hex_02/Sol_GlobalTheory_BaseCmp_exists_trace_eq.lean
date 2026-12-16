-- Prove2me | solution 1 for GlobalTheory.BaseCmp.exists_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:30:15.243298+00:00
-- url     : https://prove2.me/submissions/7a773f87-b9f5-4450-87e0-6e8b94096140

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralUniformiserActsByDilationTameKernelStatement
import Definitions.hex_29.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelVectorUnitMulDilatedFlatStatement
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatThetaQuotientAtPrincipalLevelProofStatement
import Definitions.hex_a3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTraceLevelCompatibleProofStatement
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefLatticeIndepCoefMapProofStatement
import Definitions.hex_fd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeBaseChangeSpanProofStatement
import Definitions.hex_86.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterFiniteOrderDefiniteFormsStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealizationEmbeddingCompatible
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_0d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefScale
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorMultipleKernelTranslate
import Definitions.hex_62.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsSpannedByThetaSeriesOfClassSums
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtension
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentRowsMap
import Definitions.hex_fe.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKsFormOfAlgebraicFormsIso
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_57.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentEqScaleAtResidueChar
import Definitions.hex_ce.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_KerDiag
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
import Definitions.hex_6f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleThetaKernelTameCharacter
import Definitions.hex_fe.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentatives
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_d0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseUpperBound
import Theorems.hex_60.hex_0b.Thm_GlobalTheory_BaseCmp_isWeil_of_kerDat
import Theorems.hex_51.hex_82.Thm_GlobalTheory_BaseCmp_exists_om_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_ae.hex_fc.Thm_Formalism_GM_leadingTermLemmas_fock_eq
import Theorems.hex_df.hex_02.Thm_Formalism_IndefR_Eqv_KerDiag_pureTensorO_smul
import Theorems.hex_be.hex_47.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_cA
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_bd.hex_16.Thm_Formalism_MainNotions_PlaneGram_fock_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_AdelicLatMove_toEAf_cA
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_09.hex_73.Thm_GlobalTheory_Chain_FockTDec_one_mem
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_Chain_LiftReg_Tame_congr
import Theorems.hex_00.hex_46.Thm_GlobalTheory_Chain_LiftReg_Tame_theta
import Theorems.hex_51.hex_e0.Thm_GlobalTheory_ConjTwist_BaseOf_fock_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_fd.hex_7d.Thm_GlobalTheory_ExportSeries_Base_admissible_empty_of_good
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_ExportSeries_Base_isThetaAt_vecAt
import Theorems.hex_52.hex_16.Thm_GlobalTheory_ExportSeries_Base_isThetaFunO_fock_vecAt
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_FiniteFock_pureTensorO_smul
import Theorems.hex_8e.hex_28.Thm_GlobalTheory_FlatVecSum_princ_good
import Theorems.hex_f2.hex_6f.Thm_GlobalTheory_FockCompactAction_pureTensorO_smul
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_c0.hex_09.Thm_GlobalTheory_FreeBlockTwist_cpt_sum
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_FreeBlockTwist_inCoefLat_pow
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_21.hex_2f.Thm_GlobalTheory_GalLift_Vec_theta_of_thetaAt
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_78.hex_55.Thm_GlobalTheory_HeckeParts_suppAt_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_c2.hex_50.Thm_GlobalTheory_JointHarm_isThetaFunO_of_isThetaAt
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_52.hex_71.Thm_GlobalTheory_LengthCommensurable_inf
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_98.hex_34.Thm_GlobalTheory_Mem_Top_ExportAt_congr
import Theorems.hex_43.hex_ec.Thm_GlobalTheory_OrientedHeis_om_fin_pureTensorO
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_SW_RecSum_Near_inf
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_SplitHecke_Stab_suppAt_inv
import Theorems.hex_33.hex_ba.Thm_GlobalTheory_SplitHecke_suppAt_inv
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_7d.hex_d4.Thm_GlobalTheory_SplitLinear_suppAt_inv
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_StdFrames_cpt_sg_eq_zero
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_StdFrames_natCast_mem_cP
import Theorems.hex_eb.hex_d1.Thm_GlobalTheory_StdFrames_toEAf_cA
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_T_thetaTraceLevelCompatible_proof
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_30.hex_07.Thm_GlobalTheory_UnitarySmVec_SmFam_vec
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_WeightOrderLemmas_fock_eq
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_4e.hex_7e.Thm_GlobalTheory_WeilUniq_weilDatum_unique
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseCmp
open GlobalTheory.FlatVecSum (princ princ_good)
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A} {i : Fin D.R.m}
  {B : Base (Vc D i) (Wc D i)} {ξ : Formalism.L2.Host.HChar D.host.E} {χ : (AE D)ˣ →* Circle}
  {ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {ω : WeilRep D i} {φ : WO (Vc D i) (Wc D i) → ℂ}
namespace GlobalTheory.BaseCmp
theorem _root_.solution (hC : GlobalTheory.Hk3.Core R F) (hG : QGuard R) (hV : VStd D i) (hB : B.Good) (hBo : BaseOf R i B)
    (hK : KerDat R i ξ χ ξR B.de.Q ω φ) (hχ : ChrEq B.de.chi ξ) (hQ : ∃ t, B.de.Q ⊆ R.Q t) {N : ℕ} (hN : N ≠ 0)
    (hNQ : ∀ PP ∈ B.de.Q, (N : 𝓞 D.host.E) ∈ PP.asIdeal) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ)
    (e : G ≃* G0 B.G.Pg (Wc D i).rank)
    (he : ∀ (g : G) (P : Pl D.host.E) (h : P ∈ B.G.Pg) (h' : P ∈ R.Pg) (a c : Fin (Wc D i).rank),
      (e g ⟨P, h⟩).val a c = (R.eG g ⟨P, h'⟩).val (Fin.cast (rank_Wc i) a) (Fin.cast (rank_Wc i) c))
    (hU : ∀ g, e g ∈ B.G.P.H ↔ g ∈ U)
    (hψ : ∀ (u : U) (hu : e u ∈ B.G.P.H), ((B.G.P.chi ⟨e u, hu⟩ : ℂˣ) : ℂ) = D.what₂.embLL ((ψ u : D.what₂.LLˣ) : D.what₂.LL))
    {ω' : WeilRep D i} (hω' : B.IsWeil 1 ω') :
    ∃ k ∈ GfC (Vc D i), ∃ (c : ℂ) (m : ℕ), UnitOff N c ∧ ∀ h w, InCoefLat R i h w → InCoefLat R i (h * k) (((N : ℂ) ^ m) • w) ∧
      ∀ u, levelTrace R i U ψ (singleSeries R i ω φ h w u) =
        c • B.theta ω' (h * k) (R.ioP i (PiTensorProduct.tprod ℂ u) w) := by
  obtain ⟨z, c, ⟨-, hzf, a, ha, hs⟩, hc, hz⟩ := exists_om_eq hC hG hV hB hBo hK hχ hQ hN hNQ
  have hω := isWeil_of_kerDat hBo hK hχ
  have hW : IsWeilDatumO B.F.ψ (Vc D i) (Wc D i) _ _ ω := hω
  obtain ⟨m, hm⟩ := GlobalTheory.FreeBlockTwist.inCoefLat_pow R i (hC.lev.βV i) (GlobalTheory.SplitLinear.suppAt_inv hs) (p := N) fun PP hPP => by
    rw [RingHom.map_add, RingHom.map_add, (GlobalTheory.FreeBlockTwist.cpt_sum ha PP).2 fun h => hPP (hNQ PP h), zero_add,
      GlobalTheory.StdFrames.toEAf_cA]
    exact GlobalTheory.StdFrames.cpt_sg_eq_zero ((GlobalTheory.FreeBlockTwist.cpt_sum ha _).2 fun h =>
      hPP ((GlobalTheory.StdFrames.natCast_mem_cP PP N).1 (hNQ _ h)))
  refine ⟨z⁻¹, inv_mem hzf, c, m, hc, fun h w hw => ⟨hm m le_rfl h w hw, fun u => ?_⟩⟩
  have hfθ : IsThetaFunO B.F.ψ (Vc D i) (Wc D i) (princ B).vecBase :=
    GlobalTheory.GalLift.Vec.theta_of_thetaAt hB.frame.vac.1 hB.frame.vac.2.inf
      (Base.isThetaAt_vecAt (princ_good hB) (Base.admissible_empty_of_good (princ_good hB)) _) hB.frame.vac.2.theta
  have hφ : IsThetaFunO B.F.ψ (Vc D i) (Wc D i) φ := by
    obtain ⟨⟨h1, h0⟩, e, -, h⟩ := hK.vec
    rw [hBo.ψ]
    exact GlobalTheory.JointHarm.isThetaFunO_of_isThetaAt h1 hC.models.inf h h0.theta
  set P := R.ioP i (PiTensorProduct.tprod ℂ u) w with hP
  have e1 : singleSeries R i ω φ h w u = c • (princ B).theta ω (h * z⁻¹) P := by
    funext g
    have e2 : singleSeries R i ω φ h w u g = ω (h, g) (B.F.fock φ P) 0 := by
      rw [hBo.fock_eq]
      rfl
    have e3 : ((h, g) : GA D (Vc D i) × GA D (Wc D i)) = (h * z⁻¹, g) * (z, 1) :=
      Prod.ext (inv_mul_cancel_right h z).symm (mul_one g).symm
    rw [e2, e3, map_mul, Module.End.mul_apply, Frame.fock,
      GlobalTheory.OrientedHeis.om_fin_pureTensorO B.F.ψ _ _ _ _ ω hW B.F.θ hB.frame.vac.2.inf z hzf 1 (one_mem _) _ _ _ _ φ P hφ, hz,
      Formalism.IndefR.Eqv.KerDiag.pureTensorO_smul, map_smul]
    rfl
  rw [e1, map_smul, GlobalTheory.T.thetaTraceLevelCompatible_proof D G Pl0 T0 A Ks R F hC i B hB hBo U ψ e he hU hψ ω hω]
  congr 1
  funext g
  exact congrFun (GlobalTheory.WeilUniq.weilDatum_unique D _ hB.frame.vac.1 _ _ _ _ ω ω' hω hω' _ _
    (Base.isThetaFunO_fock_vecAt hB (Base.admissible_empty_of_good hB) _ P)) 0
end GlobalTheory.BaseCmp
