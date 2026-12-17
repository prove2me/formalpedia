-- Prove2me | solution 1 for PositivityTheory.Xgn.TightHopfOrder.sub_qf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:53.272918+00:00
-- url     : https://prove2.me/submissions/593a985d-8987-4cd5-9f38-5735fc298ae6

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_10.hex_11.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinitePartExtensionCore
import Definitions.hex_b0.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGenericStatement
import Definitions.hex_4a.hex_cb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_StightBad
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_fb.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingIsoFiniteStatement
import Definitions.hex_37.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderStatement
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_30.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongOrderDividesStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPullbackCorrespondenceStatement
import Definitions.hex_d7.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExtensionOrderEqSpanStatement
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c9.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhQuot
import Definitions.hex_75.hex_70.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhTorusA
import Definitions.hex_f9.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfSub
import Definitions.hex_9c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharactersStatement
import Definitions.hex_ec.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDenOfOpen
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_6f.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MiTors
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ResFiniteOpenBtOrder
import Definitions.hex_54.hex_b7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BtOrderOfPoints
import Definitions.hex_64.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowMul
import Definitions.hex_60.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsAbFactorTens
import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Definitions.hex_cb.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFin
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_78.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherianStatement
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralClosureFiniteLocalCompleteMixedCharStatement
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_2d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePoint
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNZOfPolAt
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_0d.hex_da.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsIntegrallyClosedOfDenom
import Definitions.hex_57.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenGen
import Definitions.hex_1a.hex_41.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SplitMultiplicativeHopfOrder
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_e0.hex_07.Thm_GlobalTheory_PointQuot_exists_grpObj_of_mono
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_ReducedSubgroup_exists_grpObj_of_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_94.hex_24.Thm_GlobalTheory_Serre_IsTensor_quasiCompact
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_exists_grpObj_of_mono
import Theorems.hex_ab.hex_c3.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_flat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TightHopfOrder
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi PositivityTheory.HtPt PositivityTheory.HtPt.Mh
namespace PositivityTheory.Xgn.TightHopfOrder
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens), Γ.IsFinOpenSub U → ∃ (H : Subgroup T) (Γf : QFGroup R H) (u : Γf.G ⟶ Γ.G), (∀ t, t ∈ H ↔ ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U) ∧ IsMonHom u ∧ IsOpenImmersion u.left ∧ IsClosedImmersion u.left ∧ Set.range u.left = (U : Set Γ.G.left) ∧ IsFinite Γf.G.hom ∧ ∀ h : H, Γf.pt h ≫ u = Γ.pt h := by
  intro R _ _ T _ _ Γ U hU
  have := Γ.flat
  have := Γ.quasiFinite
  have := Γ.separated
  have := Γ.finPres
  have := Γ.gen_reduced
  have hfin := hU.finite
  have hqc : QuasiCompact (U.ι ≫ Γ.G.hom) :=
    quasiCompact_iff_forall_isAffineOpen.mpr fun _ h => (h.preimage _).isCompact
  let W : Over (Spec (CommRingCat.of R)) := Over.mk (U.ι ≫ Γ.G.hom)
  let u : W ⟶ Γ.G := Over.homMk U.ι rfl
  have : Mono u.left := inferInstanceAs (Mono U.ι)
  have : Mono u := Over.mono_of_mono_left _
  have hmem : ∀ z, u.left z ∈ U := fun z => z.2
  have hl : ∀ {Y : Over (Spec (CommRingCat.of R))} (x : Y ⟶ Γ.G), (∀ z, x.left z ∈ U) → ∃ l : Y ⟶ W, l ≫ u = x := by
    intro Y x hx
    have hr : Set.range x.left ⊆ Set.range U.ι := by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, hx z⟩, rfl⟩
    have e := IsOpenImmersion.lift_fac U.ι x.left hr
    exact ⟨Over.homMk (IsOpenImmersion.lift U.ι x.left hr) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Γ.G.hom) e).trans (Over.w x))),
      Over.OverMorphism.ext e⟩
  obtain ⟨o, ho⟩ := hl η[Γ.G] hU.one
  obtain ⟨m, hm⟩ := hl ((fst W W ≫ u) * (snd W W ≫ u)) (hU.mul _ _ _ (fun z => hmem _) (fun z => hmem _))
  obtain ⟨n, hn⟩ := hl u⁻¹ (hU.inv _ _ hmem)
  obtain ⟨grp, hu⟩ := GlobalTheory.exists_grpObj_of_mono u o m n ho (by rw [hm, Hom.mul_def, ← lift_fst_comp_snd_comp])
    (by rw [hn, Hom.inv_def])
  have comm : IsCommMonObj W := ⟨by
    rw [← cancel_mono u, Category.assoc, IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm]⟩
  choose p hp using fun h : SubOrder.subH Γ hU => hl (Γ.pt h) ((SubOrder.top_le_iff_mem _ _).1 h.2)
  let pt : SubOrder.subH Γ hU →* (genPt R ⟶ W) := MonoidHom.mk' p fun s t => by
    rw [← cancel_mono u, MonObj.mul_comp, hp, hp, hp, ← map_mul]
    rfl
  have hpl : ∀ h x, U.ι ((p h).left x) = (Γ.pt h).left x := fun h x => by
    rw [← hp h]
    rfl
  have hred : IsReduced (pullback W.hom (genPt R).hom) := by
    have : IsOpenImmersion (pullback.map W.hom (genPt R).hom Γ.G.hom (genPt R).hom U.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) := inferInstance
    exact isReduced_of_isOpenImmersion (pullback.map W.hom (genPt R).hom Γ.G.hom (genPt R).hom U.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hcl : IsClosedImmersion U.ι := by
    have : IsFinite U.ι := IsFinite.of_comp _ Γ.G.hom
    exact (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨this, inferInstance⟩
  refine ⟨SubOrder.subH Γ hU,
    { G := W
      flat := inferInstanceAs (Flat (U.ι ≫ Γ.G.hom))
      quasiFinite := inferInstanceAs (LocallyQuasiFinite (U.ι ≫ Γ.G.hom))
      separated := inferInstanceAs (IsSeparated (U.ι ≫ Γ.G.hom))
      quasiCompact := hqc
      finPres := inferInstanceAs (LocallyOfFinitePresentation (U.ι ≫ Γ.G.hom))
      pt := pt
      pt_inj := fun s t x y h => Subtype.ext (Γ.pt_inj _ _ x y
        ((hpl s x).symm.trans ((congrArg U.ι h).trans (hpl t y))))
      pt_onto := fun g hg => ?_
      gen_reduced := hred }, u, fun t => Iff.rfl, hu, (inferInstance : IsOpenImmersion U.ι), hcl,
    U.range_ι, hfin, hp⟩
  obtain ⟨t, x, hx⟩ := Γ.pt_onto (U.ι g) hg
  have ht : t ∈ SubOrder.subH Γ hU := (SubOrder.top_le_iff_mem _ _).2 fun z => by
    rw [Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) z x]
    exact hx ▸ hmem g
  exact ⟨⟨t, ht⟩, x, U.ι.isOpenEmbedding.injective ((hpl ⟨t, ht⟩ x).trans hx)⟩
end PositivityTheory.Xgn.TightHopfOrder
