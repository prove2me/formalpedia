-- Prove2me | solution 1 for GlobalTheory.JetRank.finrank_cusp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:33:22.654591+00:00
-- url     : https://prove2.me/submissions/090a6413-672b-4ef4-b53f-5a1cc978a8cc

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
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
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeBotOfNotMem
import Definitions.hex_2e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyConnectedStr
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_4b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonemptyStatement
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_d7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalIntegralWeightSectionStatement
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImplyStatement
import Definitions.hex_d8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProportionalPositiveVolumesStatement
import Definitions.hex_a4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPrincipalisationBoundStatement
import Definitions.hex_58.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivLeSubMulDiv
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralBaseChangeRationalFunctionFieldFiniteVStatement
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLeStatement
import Definitions.hex_47.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEqStatement
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionNefLeCuspFormGrowthStatement
import Definitions.hex_35.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystemStatement
import Definitions.hex_9f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankComponentWeightInvariance
import Theorems.hex_2c.hex_49.Thm_GlobalTheory_JetRank_interNum_cons_le
import Theorems.hex_c8.hex_60.Thm_GlobalTheory_JetRank_globalSections_dim_le_of_intersection_bound
import Theorems.hex_cc.hex_c7.Thm_GlobalTheory_JetRank_topSelf_moving
import Theorems.hex_f8.hex_61.Thm_GlobalTheory_JetRank_topSelf_pull
import Theorems.hex_b1.hex_fe.Thm_GlobalTheory_JetRank_cls_nsmul
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_8a.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_eq
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_48.hex_e6.Thm_Formalism_FourierDecayAlt_P_S6x5_finrank_eq
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_a7.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_nonempty
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_3c.hex_c1.Thm_Formalism_GradedWeylDivisibility_compDeg
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_6d.hex_c2.Thm_Formalism_L2_Herm_ClassTie_nonempty
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_eb.hex_b8.Thm_GlobalTheory_CompHS_Cartier_mem_nonzeroLocus
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_CompHS_Modif_geometricallyConnected_str
import Theorems.hex_33.hex_0a.Thm_GlobalTheory_CompHS_nonempty_resol
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_cd.hex_e6.Thm_GlobalTheory_EX_TieCoreAt_space
import Theorems.hex_4c.hex_c0.Thm_GlobalTheory_EtaCard_finrank_eq
import Theorems.hex_e6.hex_9e.Thm_GlobalTheory_Ex_OneGen_SecRel_mem_nonzeroLocus
import Theorems.hex_b6.hex_24.Thm_GlobalTheory_ExactSeq_finrank_le
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_cb.hex_33.Thm_GlobalTheory_FieldSize_RayDegree_finrank_le
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_IsFracImage_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f0.hex_c9.Thm_GlobalTheory_IsGenerated_isNef_of_isProjOver
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_a6.hex_e2.Thm_GlobalTheory_LatticeCovolumeL2_key
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_LogDescent_key
import Theorems.hex_40.hex_ac.Thm_GlobalTheory_LogPole_CellSection_Carries_nonempty
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_77.hex_33.Thm_GlobalTheory_SW_IsType_finrank_eq
import Theorems.hex_c4.hex_1f.Thm_GlobalTheory_SW_Nbr_finrank_eq
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_SepCusp_cls_nsmul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6f.hex_30.Thm_GlobalTheory_SymSignature_finrank_le
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fc.hex_aa.Thm_GlobalTheory_T_topSelfIntersection_nef_le_cuspFormGrowth
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_3d.hex_1a.Thm_GlobalTheory_ThetaOfArc_Same_mem_nonzeroLocus
import Theorems.hex_bd.hex_27.Thm_GlobalTheory_ThetaUnit_IsPullTerm_mem_nonzeroLocus
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_9d.hex_0f.Thm_GlobalTheory_TorusCoord_finrank_eq
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_TypeDatumRefactor_key
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_Vanishing_H0_finrank_top
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_Vanishing_finite_top
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1f.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_FD_FinrankRieszBounds_finrank_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_2d.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTorusFrame_finrank_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
open Limits
open GlobalTheory GlobalTheory.JetRank
open NumberField Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.HSApp
open GlobalTheory.AllWt (wtOf cuspOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {X : FlagCover Y} {Z : Comp Xo c} {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}
namespace GlobalTheory.JetRank
theorem _root_.solution (hQ : GlobalTheory.HSCore.Quoted) (hPr : GlobalTheory.Published.Principalisation) (hV : IsVariety₀ X Z) (hD : 1 ≤ dimFlag Dw)
    (hC : ∀ la, CuspIso X Z U la) {u la : AllWt.Weight Dw} (hF : FreeOnOpen X Z U u)
    (hB : GlobalTheory.DegVal.BirOn U Z (wtOf Dw u 0)) {n a : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hG : GlobalTheory.CompHt.growthOn U Z (wtOf Dw u 0) = ENNReal.ofReal v)
    (hn : letI := algebraΓOfHom (str₀ X Z)
      IsNef c.F (L₀ X Z u) ∧ IsNef c.F (L₀ X Z la) ∧ IsNef c.F (L₀ X Z (n • u - la)))
    (h : n * v < (a + 1) * (GlobalTheory.CompHt.compDeg U Z (wtOf Dw u 0) : ℝ)) :
    Module.finrank c.F (Cusp Z U la) ≤ (a + dimFlag Dw).choose (dimFlag Dw) * GlobalTheory.CompHt.compDeg U Z (wtOf Dw u 0) := by
  letI := algebraΓOfHom (str₀ X Z)
  obtain ⟨hs, hp, hc⟩ := id hV
  have : ConnectedSpace (Y₀ X Z) := GeometricallyConnected.connectedSpace_of_subsingleton (str₀ X Z)
  obtain ⟨R⟩ := nonempty_resol hPr hs hp hc (dense_U₀ X Z).nonempty (common₀ X Z) hF hF
  letI := algebraΓOfHom R.str
  have hc' := GlobalTheory.CompHS.Modif.geometricallyConnected_str _ _ _ _ _ R.toModif hs hc (dense_U₀ _ _)
  obtain ⟨_, hp', hd', h0, hpull⟩ := topSelf_pull hQ.nef hs hp hc hD R.toModif hc'
  obtain ⟨hgen, hdeg⟩ := topSelf_moving hQ R.toModif R.Δ₁ hV hD (hC u).1 hF hB
  have hne : ∃ f : Cusp Z U u, f ≠ 0 := by
    by_contra! h0
    exact hB.1 (LinearMap.ext fun f => by rw [h0 f, map_zero]; rfl)
  have htop := GlobalTheory.T.topSelfIntersection_nef_le_cuspFormGrowth hQ.nef E H Dw l Xo c Y X Z r U u hV hD hC hne hn.1
  rw [hG, ENNReal.ofReal_le_ofReal_iff hv, ← (hpull _ hn.1).2] at htop
  obtain ⟨d, hd⟩ : ∃ d, dimFlag Dw = d + 1 := ⟨dimFlag Dw - 1, by omega⟩
  have hP : HasNonzeroSec R.Δ₁.P := by
    obtain ⟨z, hz⟩ := R.dense.nonempty
    exact ⟨_, sec_ne_zero_of_mem ((R.Δ₁.mem_nonzeroLocus z).2 (R.notMem_support hF z (R.off_eq.ge hz)))⟩
  have hch := interNum_cons_le hQ.nef hp' (d := d) (hd ▸ hd'.le) (hpull _ hn.2.1).1 (hgen.isNef_of_isProjOver hp')
    (hpull _ hn.1).1 R.Δ₁.isLB (hpull _ hn.2.2).1 n hP
    (by rw [cls_div (hpull _ hn.1).1.isLB R.Δ₁.isLB, sub_add_cancel])
    ((cls_nsmul R.com u n).symm.trans ((congrArg (fun a => cls (R.pb a) (R.com.isLB a)) (add_sub_cancel la (n • u)).symm).trans
      (cls_common_add R.com _ _)))
  have key := globalSections_dim_le_of_intersection_bound hQ.nef (dimFlag Dw) c.F R.X hp' hd'.le hgen a (hpull _ hn.2.1).1.isLB fun e he => by
    obtain rfl : d = e := by omega
    rw [hdeg]
    rw [congrArg (topSelfIntersection c.F _) hd.symm] at hch
    have h₁ : ((interNum c.F (structureModule R.X) (Fin.cons (R.pb la) (fun _ : Fin d => R.Δ₁.moving) : Fin (d + 1) → LB R.X) : ℤ) : ℝ) ≤
      n * (topSelfIntersection c.F (R.pb u) (dimFlag Dw) : ℝ) := by exact_mod_cast hch
    have h₂ := h₁.trans_lt ((mul_le_mul_of_nonneg_left htop n.cast_nonneg).trans_lt h)
    exact_mod_cast h₂
  rw [hdeg, h0 _ (isLB_L₀ X Z la), ← H0.finrank_top] at key
  have := finite_top hp (isLB_L₀ X Z la)
  have h₃ := (hC la).1.equiv.finrank_eq.trans_le (space X Z U la).finrank_le
  exact h₃.trans (by exact_mod_cast key)
end GlobalTheory.JetRank
