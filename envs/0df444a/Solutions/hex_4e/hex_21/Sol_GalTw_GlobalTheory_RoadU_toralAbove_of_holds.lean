-- Prove2me | solution 1 for GalTw.GlobalTheory.RoadU.toralAbove_of_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T03:11:06.866687+00:00
-- url     : https://prove2.me/submissions/c56cfee0-36df-42c4-ae7d-e73fd9ef2a04

import Mathlib
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PstIneAt
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_FrobeniusCharpolyOfUnlinkedUnramifiedSupport
import Definitions.hex_54.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeaklyAttachedGaloisRepresentationBaseChangeRest
import Definitions.hex_ee.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsLpDimMono0CharPol
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharPolEqOfDegNeZero
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRestrictionWdCompatible
import Definitions.hex_b1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemWeilGroupAtPlaceOfFixesExtension
import Definitions.hex_92.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsModelOfMem
import Definitions.hex_56.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsWdPst
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstAtOfIsCrysAt
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPstOfIsSst
import Definitions.hex_f7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CrystallineDecompositionGroupNoMonodromy
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeIffLocalComponentSatake
import Definitions.hex_8a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSphericalOfHasSatGL
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Definitions.hex_12.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_ToralAboveOfHolds
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_97.hex_25.Thm_CompanionTheory_RgGu_NR_CuspPair_key
import Theorems.hex_4a.hex_68.Thm_CompanionTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_28.hex_87.Thm_GalTw_GlobalTheory_T_frobenius_charpoly_of_unlinked_unramified_support
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_c8.hex_cb.Thm_GlobalTheory_AboveLRes_exists_bridge
import Theorems.hex_c7.hex_57.Thm_GlobalTheory_AboveLRes_isPstAt_of_resTo
import Theorems.hex_a4.hex_8a.Thm_GlobalTheory_AboveLRes_wdAt_resTo
import Theorems.hex_20.hex_8d.Thm_GlobalTheory_AboveL_charPol_eq_of_deg_ne_zero
import Theorems.hex_30.hex_90.Thm_GlobalTheory_AboveL_mem_weil_of_fix
import Theorems.hex_86.hex_c7.Thm_GlobalTheory_AboveL_restricts_lpDim_mono0_charPol
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f2.hex_8d.Thm_GlobalTheory_Cong_satake_locComp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_13.hex_30.Thm_GlobalTheory_CrysNoMono_crystalline_decompositionGroup_no_monodromy
import Theorems.hex_94.hex_ca.Thm_GlobalTheory_CrysSst_isSstAt_of_isCrysAt
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_DRFil_crys
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_GalCut_InScope_all
import Theorems.hex_35.hex_7f.Thm_GlobalTheory_GalCut_IwaAll_isPstAt_of_isSstAt
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_GalCut_weak_comp_res
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_30.hex_33.Thm_GlobalTheory_InvBilinTest_key
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_e7.hex_45.Thm_GlobalTheory_OneBasis_Bridge_exists_bridge
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_be.hex_7a.Thm_GlobalTheory_PtCore_PtFam_frob
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_37.Thm_GlobalTheory_RapidDecayReal_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bb.hex_b2.Thm_GlobalTheory_TempSatUnr_isSpherical_of_hasSatGL
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_TripleLocal_IsAttachedAway_frob
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_WeilDeligne_charpoly_diagEnd
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_automorphicFormsFiniteGL
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_83.hex_84.Thm_PI_OmFibreUniq_W_SdCore_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_00.hex_f0.Thm_PositivityTheory_RgGu_NR_CuspPair_key
import Theorems.hex_ef.hex_e3.Thm_PositivityTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RoadU
open GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GalTw.GlobalTheory GalTw.GlobalTheory.RoadU
namespace GalTw.GlobalTheory.RoadU
theorem _root_.solution : UpperTheory.Gal.ToralGalois.Inq → GlobalTheory.RoadU.SphericalLevelCondition .all .crys → GlobalTheory.RoadU.SphericalLevelCondition .all .phi → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n) (χ : HChar (maximalRealSubfield E)), InScope .all l π χ → ∀ r : G E Ω →* GL (Fin n) (Qbar l), Weak π ι r → ∀ (w : HeightOneSpectrum (𝓞 E)), ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w) σ, π.IsLocComp w σ → ∀ (ξ : Fin n → ((w.adicCompletion E)ˣ →* ℂˣ)) (hξ : ∀ j, IsSmoothChar (ξ j)), HasSupport (algNorm σ).rep (chars ξ hξ) → Unlinked (chars ξ hξ) → ∀ a : Weil h →* (w.adicCompletion E)ˣ, IsLocalArtin h a → ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : GlobalTheory.Pst.Induces Bw), IsPstAt P Bw (r.comp (Dec (F := E) A).subtype) ∧ (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).mono0 ∧ ∀ g : Weil h, (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).charPol g = ∏ j, (X - C ((ξ j (a g) : ℂˣ) : ℂ)) := by
  intro hI hC hF E Ω _ _ _ _ _ _ l _ ι n hn π χ hπ r hr w hl A h σ hσ ξ hξ hsupp hunl a ha P AI hT O _ _ _ Bw hj
  have key : ∀ g : Weil h, deg g ≠ 0 →
      IsPstAt P Bw (r.comp (Dec (F := E) A).subtype) ∧
      (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).mono0 ∧
      (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).charPol g = ∏ j, (X - C ((ξ j (a g) : ℂˣ) : ℂ)) := by
    intro g hg
    obtain ⟨M, _, _, _, _, _, _, _, u, h', Q, χ', hQ, hlift, hfix, B, hB, hchar⟩ :=
      GlobalTheory.T.frobenius_charpoly_of_unlinked_unramified_support hI Ω E l ι n hn π χ hπ r hr w A h σ hσ ξ hξ hsupp hunl a ha g hg
    have hr' : Weak Q ι (resTo M r) := GlobalTheory.GalCut.weak_comp_res E M Ω l ι n π Q hlift r hr
    obtain ⟨τ, hτ, -⟩ := GlobalTheory.CuspRep.LocEx.exists_isLocComp GlobalTheory.automorphicFormsFiniteGL M n Q u
    have hsph : IsSpherical τ.ρ :=
      GlobalTheory.TempSatUnr.isSpherical_of_hasSatGL (((GlobalTheory.Cong.satake_locComp M n Q u τ hτ).1 B).1 hB)
    have hcl : ClauseAt .crys Q ι (resTo M r) u := hC M Ω l ι n hn Q χ' hQ (resTo M r) hr' u trivial B hB
    have hph : SphAt .phi Q ι (resTo M r) u B := hF M Ω l ι n hn Q χ' hQ (resTo M r) hr' u trivial B hB
    obtain ⟨LL₀, Bw₀, hjj₀, -, -⟩ := GlobalTheory.AboveLRes.exists_bridge (L := M) Bw hj Bw.LL
    have hj₀ : GlobalTheory.Pst.Induces Bw₀ := fun x => by rw [hjj₀]; exact hj x
    have hc₀ := hcl P AI hT A h' _ Bw₀ hj₀ τ hτ hsph
    have hp₀ : IsPstAt P Bw₀ ((resTo M r).comp (Dec (F := M) A).subtype) :=
      GlobalTheory.GalCut.IwaAll.isPstAt_of_isSstAt P AI hT Bw₀ _
        (GlobalTheory.CrysSst.isSstAt_of_isCrysAt l P AI hT M Ω _ _ Bw₀ n _ hc₀)
    have hpst : IsPstAt P Bw (r.comp (Dec (F := E) A).subtype) :=
      GlobalTheory.AboveLRes.isPstAt_of_resTo E M Ω A l P AI hT n r hr.1 O _ Bw Bw₀ hj hj₀ hp₀
    obtain ⟨O', _, _, _, Bw', hj', -, hres⟩ :=
      GlobalTheory.AboveLRes.wdAt_resTo E M Ω A w u h h' l ι P AI hT n r O Bw hj hpst
    obtain ⟨-, hmono, hcp⟩ := GlobalTheory.AboveL.restricts_lpDim_mono0_charPol E M Ω A w u h h' _ _ hres
    have hc' := hcl P AI hT A h' O' Bw' hj' τ hτ hsph
    let g' : G M Ω := AlgEquiv.ofRingEquiv (f := (g : G E Ω).toRingEquiv) hfix
    have hmem : g' ∈ Weil h' := GlobalTheory.AboveL.mem_weil_of_fix E M Ω A w u h h' g g' fun _ => rfl
    refine ⟨hpst, hmono.mp (GlobalTheory.CrysNoMono.crystalline_decompositionGroup_no_monodromy M Ω l ι n P u A h' O' Bw' hj' _ hc'), ?_⟩
    rw [← hcp g ⟨g', hmem⟩ fun _ => rfl, hph P AI hT A h' O' Bw' hj' ⟨g', hmem⟩]
    exact hchar g ⟨g', hmem⟩ fun _ => rfl
  have hy : ∀ g : Weil h, (WD.mk (WDRep.ofChars h (fun j : Fin n => (ξ j).comp a) fun j => ha.smooth (hξ j))).charPol g =
      ∏ j, (X - C ((ξ j (a g) : ℂˣ) : ℂ)) := by
    intro g
    rw [WD.charPol_mk, WDRep.ofChars_ρ, charpoly_diagEnd]
    rfl
  obtain ⟨hpst, hmono, -⟩ := key (frob h) (by rw [deg_frob]; exact one_ne_zero)
  refine ⟨hpst, hmono, fun g => ?_⟩
  rw [← hy g]
  exact GlobalTheory.AboveL.charPol_eq_of_deg_ne_zero E Ω A w h _ _ (fun g hg => (key g hg).2.2.trans (hy g).symm) g
end GalTw.GlobalTheory.RoadU
