-- Prove2me | solution 1 for GlobalTheory.CoverDatum.datum_eq_hat_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:24.04061+00:00
-- url     : https://prove2.me/submissions/61348001-79af-4cfe-bdae-cb33950ae9ca

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Definitions.hex_17.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfRhoEqZero
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_CoverDatum_rho_eq_zero
import Theorems.hex_23.hex_2e.Thm_GlobalTheory_CoverDatum_mem_of_rho_eq_zero
import Theorems.hex_4c.hex_45.Thm_GlobalTheory_CoverDatum_rank_eq
import Theorems.hex_bd.hex_ec.Thm_GlobalTheory_CoverDatum_topDatum_congr
import Theorems.hex_5c.hex_91.Thm_GlobalTheory_CoverDatum_psi_value_full
import Theorems.hex_12.hex_6f.Thm_GlobalTheory_CoverDatum_res_mem
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_CoverDatum_places_half
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_3b.hex_f5.Thm_Formalism_L2_Indef_Tree_DepthTie_bar_bar
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_AdTh_MovedDatum_natCast_mem_Mb
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_89.hex_40.Thm_GlobalTheory_AdjMove_uMat_eq
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_BasePoint_rho_ker
import Theorems.hex_93.hex_10.Thm_GlobalTheory_BasePoint_rho_onto
import Theorems.hex_f6.hex_46.Thm_GlobalTheory_BasePoint_rho_smul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_82.hex_82.Thm_GlobalTheory_CharacterFunction_natCast_mem_half
import Theorems.hex_67.hex_bf.Thm_GlobalTheory_ClassScalarCompare_bar_bar
import Theorems.hex_f8.hex_df.Thm_GlobalTheory_ClassSumRule_natCast_mem
import Theorems.hex_ac.hex_f7.Thm_GlobalTheory_CompRat_ConjIsometry_bar_bar
import Theorems.hex_c9.hex_dc.Thm_GlobalTheory_CoverDatum_exists_move
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_CoverTransform_hatC_eq_datum
import Theorems.hex_23.hex_64.Thm_GlobalTheory_DatumInverseCharacter_bar_bar
import Theorems.hex_d8.hex_e1.Thm_GlobalTheory_DatumInverseCharacter_qRep_spec
import Theorems.hex_a0.hex_95.Thm_GlobalTheory_Dict_CoverFourier_natCast_mem
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_51.hex_ca.Thm_GlobalTheory_FrameReadHw_PM_mul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_HeckeTate_bar_bar
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_93.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardHermitianSpace_rank_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_IsUnfEx_exists_xi
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_3b.hex_2a.Thm_GlobalTheory_Ker_FockAlg_rho_smul
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_LevelDatum_rowP_int
import Theorems.hex_99.hex_62.Thm_GlobalTheory_LevelDatum_uMat_eq
import Theorems.hex_e9.hex_56.Thm_GlobalTheory_LevelGroupTest_natCast_mem_half
import Theorems.hex_26.hex_ba.Thm_GlobalTheory_LevelIsometry_bar_bar
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_LevelQuotUnram_natCast_mem_Mb
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_Member_exists_iotaOK
import Theorems.hex_4a.hex_7c.Thm_GlobalTheory_Member_isDetRoot_laws
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_b1.hex_93.Thm_GlobalTheory_NormOneChar_bar_bar
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_NormOneChar_exists_xi
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_91.hex_6e.Thm_GlobalTheory_OnCmp_rank_W_le_V
import Theorems.hex_06.hex_97.Thm_GlobalTheory_OnCmp_readsOnly_omegaFree
import Theorems.hex_6f.hex_51.Thm_GlobalTheory_OnTies_IsRightMul_mul
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_OneMapTuples_InForms_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_c8.hex_7e.Thm_GlobalTheory_PinCoord_exists_const_eq_inv_char
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_PinnedClassSum_natCast_mem_Mb
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_PinnedData_rowP_int
import Theorems.hex_c1.hex_2f.Thm_GlobalTheory_PinnedData_uMat_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_SimMb_bar_bar
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_8f.hex_7c.Thm_GlobalTheory_TraceLattice_natCast_mem_half
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_TupleCover_exists_xi
import Theorems.hex_92.hex_b0.Thm_GlobalTheory_TupleCover_iotaOK_and_frame
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_UnRep_StdInhab_bar_bar
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnitaryCharacter_exists_move
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_VecInv_Stab_mul
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_4f.hex_10.Thm_GlobalTheory_VecInv_UnrOff_inv
import Theorems.hex_b5.hex_47.Thm_GlobalTheory_VecInv_UnrOff_mul
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_WeightZeroValue_Keeps_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CoverDatum
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : Full D) [Algebra T.J.Q.c.F D.what₂.LL] (R : RealDat D A T.J.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (fw : FWTie T.J R κ v₀) (O : ∀ i, OMDat T.J.toCore R i Unit (fun _ => A.μ0)) (hT : LawsFull T), GlobalTheory.Hk3.Core R F → ∀ (i : Fin D.R.m), OMPins T.J R κ v₀ O i → R.βV i = 1 → ∀ (v : HeightOneSpectrum (𝓞 D.what₂.LL)), v ∈ R.twPl → R.tup_mu_on → QGuard R → GlobalTheory.FinalJoin2.FieldOK0 D (ownAt D v) → Formalism.L2.Host.ValLL0 D R.C → (∀ x, (((R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)).1 x : ℂˣ) : ℂ) ∈ D.what₂.embLL.range) → T.J.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal → RunPin (T := T) R i (κ i).n v (ownAt D v) → ∀ (ℓ : G → (LaMod (T.Q.Dw ((i : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((i : ℕ) + 1)) T.Q.l)), LevelPin (T := T) R i ℓ → ActionPin (T := T) (R := R) hT.p fw i ℓ → ∀ χ ξR ω φ, KerDat R i (R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)) χ ξR (placesOver R (R.mu v) (ownAt D v)) ω φ → ∀ (x₀ : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La), AdmX (l := T.Q.l) true x₀ → ∃ (y₀ : ∀ PP : Pl D.host.E, Matrix (Fin (Vc D i).rank) (Fin (Wc D i).rank) (kP PP)) (ζ : ℂ) (φc : (Fin (Vc D i).rank → LevQc (T.Q.Dw ((i : ℕ) + 1)) (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂) → ℂ), (∀ PP ∈ R.Pg, (y₀ PP).rank = (Wc D i).rank) ∧ ζ ∈ D.what₂.embLL.range ∧ (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) ∧ GlobalTheory.AdTh.hatC (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂ φc = (fun q => ζ * (O i).s0 ((T.dδ ((i : ℕ) + 1) (Vc D i).rank).eF.symm ((T.dδ ((i : ℕ) + 1) (Vc D i).rank).w x₀ q))) ∧ PhiOf R i (placesOver R (R.mu v) (ownAt D v)) (omegaFree R i (placesOver R (R.mu v) (ownAt D v)) ξR y₀) (iotaW T.J i) (Mfr (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂ • ⊤) φc ∧ (∀ PP, PP ∈ R.Pg ∨ PP ∈ (placesOver R (R.mu v) (ownAt D v)) → (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂.Mb ≤ PP.asIdeal ∧ ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) ∧ (∀ PP, PP ∈ R.Pg ∨ PP ∈ (placesOver R (R.mu v) (ownAt D v)) → ((badN D * (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂.M : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) := by
  intro D G _ _ Pl0 T0 A T _ R F κ v₀ fw O hT hC i hO hβV v _ _ hG _ _ hdel hMb hrun ℓ _ _ χ ξR ω φ hker x₀ hadm
  classical
  have hj : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
  have hL := hC.lev
  have hd := hT.sh.dLev _ hj (Vc D i).rank
  have hA₂ := hT.lvA _ hj (Vc D i).rank
  have hhalf := hT.halfI _ hj (Vc D i).rank
  obtain ⟨ph, ψ, xJ, -, hpin, htie⟩ := hT.sh.dPhi _ hj (Vc D i).rank (r_le_V i)
  have hpd : (T.dδ ((i : ℕ) + 1) (Vc D i).rank).pd = ownAt D v := by
    obtain ⟨p, -, hp⟩ := hT.sh.dPd
    exact (hp _ hj _).trans ((hp _ hj _).symm.trans hrun.2.1)
  obtain ⟨-, -, hQI, χ', hχ', hxi⟩ := hrun
  rw [← hhalf] at hQI
  have hpsi := psi_value_full T hT _ hj (Vc D i).rank (Wc D i) (hT.j.spaceW _ hj _ T.J.toCore.good_σ₀) (rank_Wc i)
  obtain ⟨hio, -⟩ := GlobalTheory.TupleCover.iotaOK_and_frame T.J hT.j _ hj _ T.J.toCore.good_σ₀ (Wc D i)
    (hT.j.spaceW _ hj _ T.J.toCore.good_σ₀) (rank_Wc i)
  change GlobalTheory.Member.IotaOK (T.Q.Dw ((i : ℕ) + 1)) (Wc D i) (iotaW T.J i) at hio
  have hpq : (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q = (Wc D i).rank :=
    (GlobalTheory.Member.exists_iotaOK D T.J.Q hT.j.pins _ hj).2.1.trans (rank_Wc i).symm
  have hpos : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q := GlobalTheory.ShortMove.rank_eq hT.j.pins hj
  have hguard : ∀ PP, PP ∈ R.Pg ∨ PP ∈ placesOver R (R.mu v) (ownAt D v) →
      ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := by
    rintro PP (h | h)
    · exact (hO.2.tuple ()).half.2.2 PP (Or.inl h)
    · exact hG.2 _ PP (Finset.mem_filter.1 h).1
  have hV : (Vc D i).gram = 1 := hO.2.lift.std.1
  change T.Q.l.Mb = _ at hMb
  change ∃ y₀ ζ φc, _ ∧ _ ∧ _ ∧ _ = (fun q => ζ * (((T.dδ ((i : ℕ) + 1) (Vc D i).rank).eF.symm
    ((T.dδ ((i : ℕ) + 1) (Vc D i).rank).w x₀ q) : T.Q.c.F) : ℂ)) ∧ _
  obtain ⟨N, hN, ho⟩ := hker.fin
  obtain ⟨xi', hx1, -, hx3, hx4⟩ := GlobalTheory.TupleCover.exists_xi D (Wc D i) χ' _ hχ' N hN ho hker.triv hker.tame
  have hxx : ∀ g : GA D (Wc D i), T.xi (Matrix.GeneralLinearGroup.det (finHom (Wc D i) g)) =
      xi' (Matrix.GeneralLinearGroup.det (finHom (Wc D i) g)) := fun g => by
    obtain ⟨z, hz⟩ := (GlobalTheory.Member.isDetRoot_laws D (Wc D i)).1 g
    exact Units.ext ((hxi g z hz).trans (hx1 g z hz).symm)
  replace hpsi := hpsi N hN (fun g => by rw [hxx, hx4]) (fun γ hγ => (hxx γ).trans (hx3 γ hγ)) ψ htie
  obtain ⟨-, e, he, -⟩ := hker.vec
  have hi : ∀ x a, GlobalTheory.LevelDatum.rowP (Wc D i) (R.βW i) e (iotaW T.J i x) a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun x a => GlobalTheory.LevelDatum.rowP_int _ _ _ (hL.βW i) e _ he (fun PP h => hguard PP (Finset.mem_union.1 h)) _
      (hio.emb.2.le (LinearMap.mem_range_self _ x)) a
  have hrow : ∀ (x : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La) b a,
      uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e (fun b => iotaW T.J i (x b)) b a =
        GlobalTheory.LevelDatum.rowP (Wc D i) (R.βW i) e (iotaW T.J i (x b)) a := fun x b a => by
    rw [GlobalTheory.LevelDatum.uMat_eq _ _ hV, hβV, inv_one, Units.val_one]
    exact congrFun (Matrix.one_mulVec fun b' => GlobalTheory.LevelDatum.rowP (Wc D i) (R.βW i) e (iotaW T.J i (x b')) a) b
  have hint : ∀ x : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La,
      IsIntM (uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e fun b => iotaW T.J i (x b)) := fun x b a => by
    rw [hrow]; exact hi _ _
  have hmove := exists_move (Vc D i) (Wc D i) (R.βV i) (R.βW i) (hL.βW i) e _ (iotaW T.J i) hio hpos hd hA₂ hint T.xi hχ' hxi
    hker.tame _ ξR hker.res hQI (fun P => (hker.ram P).1) ψ hpsi
  have hτ : ∀ c, ((T.Q.H.bar c : 𝓞 D.host.E) : D.host.E) = D.sp.cm.sig (c : D.host.E) := fun c => T.Q.H.bar_eq c
  obtain ⟨ρ, hred, hs, hon, hk0⟩ : ∃ ρ : ∀ P : Pl D.host.E, Fin (Wc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La →+ kP P,
      (∀ P (x : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La),
        redM P (uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e fun b => iotaW T.J i (x b)) = Matrix.of fun b a => ρ P a (x b)) ∧
      (∀ P a t x, ρ P a (t • x) = Ideal.Quotient.mk P.asIdeal (T.Q.H.bar t) * ρ P a x) ∧
      (∀ t : ∀ P : Pl D.host.E, Fin (Wc D i).rank → kP P, ∃ x, ∀ P ∈ R.Pg ∪ placesOver R (R.mu v) (ownAt D v), ∀ a,
        ρ P a x = t P a) ∧
      ∀ x, (∀ P ∈ R.Pg ∪ placesOver R (R.mu v) (ownAt D v), ∀ a, ρ P a x = 0) →
        x ∈ ((∏ P ∈ R.Pg ∪ placesOver R (R.mu v) (ownAt D v), P.asIdeal).map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • ⊤ :
          Submodule (𝓞 D.host.E) (T.Q.Dw ((i : ℕ) + 1)).La) :=
    ⟨GlobalTheory.BasePoint.rho (Wc D i) (R.βW i) e (iotaW T.J i) hi, fun P x => Matrix.ext fun b a => by
                 rw [redM, dif_pos (hint x b a)]
                 exact congrArg _ (Subtype.ext (hrow x b a)),
      fun P a t x => GlobalTheory.BasePoint.rho_smul _ _ _ _ hi P a t _ (hτ t) x,
      GlobalTheory.BasePoint.rho_onto _ _ _ _ hi (hL.βW i) hio.emb he fun PP h h' =>
        hguard PP (Finset.mem_union.1 h) (by rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ h'),
      GlobalTheory.BasePoint.rho_ker _ _ _ _ hi (hL.βW i) hio.emb he (fun PP h => hguard PP (Finset.mem_union.1 h)) _ hτ⟩
  have hM := hd.2.1
  have hMb₂ := hd.2.2.2.1
  have hpI := GlobalTheory.CharacterFunction.natCast_mem_half hM hMb₂
  have hQprod := places_half R.C v T.Q.H (hpd ▸ hpI) hd.2.2.2.2.1 _ hQI hker.pl fun P => (hker.ram P).1
  have hres := hker.res
  clear hker hpsi hrow hi htie hA₂ hhalf hpd
  generalize T.dδ ((i : ℕ) + 1) (Vc D i).rank = d at *
  generalize placesOver R (R.mu v) (ownAt D v) = Q at *
  have hbb := LevelPairing.bar_bar T.Q.H
  have hPg : ∀ P ∈ R.Pg, T.Q.l.Mb ≤ P.asIdeal := fun P hP => hMb.le.trans (Ideal.prod_le_inf.trans (Finset.inf_le hP))
  have hle : ∀ P, P ∈ R.Pg ∨ P ∈ Q → d.l₂.Mb ≤ P.asIdeal := by
    rintro P (h | h)
    · exact (hMb₂.le.trans Ideal.mul_le_left).trans (hPg P h)
    · exact (hMb₂.le.trans Ideal.mul_le_right).trans (hQI P h)
  have hpJ := Ideal.mem_map_of_mem (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) hpI
  rw [map_natCast] at hpJ
  have hMM : (T.Q.l.M : 𝓞 D.host.E) ∈ Mfr T.Q.l := (GlobalTheory.ClassSumRule.natCast_mem T.Q.l).2
  obtain ⟨α, β, hαβ⟩ := Nat.Coprime.cast (R := 𝓞 D.host.E) hd.2.2.1
  have hsplit : ∀ x : (T.Q.Dw ((i : ℕ) + 1)).La, x = α • d.pd • x + β • T.Q.l.M • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 D.host.E), ← Nat.cast_smul_eq_nsmul (𝓞 D.host.E), smul_smul, smul_smul, ← add_smul, hαβ,
      one_smul]
  have hpmem : ∀ x : (T.Q.Dw ((i : ℕ) + 1)).La, d.pd • x ∈ (d.I.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • ⊤ :
      Submodule (𝓞 D.host.E) (T.Q.Dw ((i : ℕ) + 1)).La) := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 D.host.E)]; exact Submodule.smul_mem_smul hpJ trivial
  have hMmem : ∀ x : (T.Q.Dw ((i : ℕ) + 1)).La, T.Q.l.M • x ∈ (Mfr T.Q.l • ⊤ :
      Submodule (𝓞 D.host.E) (T.Q.Dw ((i : ℕ) + 1)).La) := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 D.host.E)]; exact Submodule.smul_mem_smul hMM trivial
  obtain ⟨u, hu⟩ := GlobalTheory.PinCoord.exists_const_eq_inv_char _ _ _ _ _ _ _ d hd ph ψ xJ hpin _ hpq (rank_W_le_V i) Q ξR (fun P a => T.Q.l.M • ρ P a)
    (fun P a t x => by rw [AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, hs, mul_smul_comm])
    (fun x => ⟨fun hx P hP a => by
        rw [AddMonoidHom.nsmul_apply, rho_eq_zero T.Q.H.bar ρ hs (hQI P hP) hbb hx, smul_zero],
      fun hx => by
        have h1 := Submodule.smul_mono_left (Ideal.map_mono hQprod) (mem_of_rho_eq_zero T.Q.H.bar ρ hs hbb
          Finset.subset_union_right hk0 (T.Q.l.M • x) fun P hP a => (map_nsmul _ _ _).trans (hx P hP a))
        rw [hsplit x]
        exact add_mem (Submodule.smul_mem _ _ (hpmem x)) (Submodule.smul_mem _ _ h1)⟩)
    (fun t => by
      obtain ⟨x, hx⟩ := hon t
      refine ⟨β • x, fun P hP a => ?_⟩
      rw [← hx P (Finset.mem_union_right _ hP) a, AddMonoidHom.nsmul_apply, ← map_nsmul, smul_comm]
      conv_rhs => rw [hsplit x, map_add,
        rho_eq_zero T.Q.H.bar ρ hs (hQI P hP) hbb (Submodule.smul_mem _ _ (hpmem x)), zero_add])
    (fun k => by
      obtain ⟨f, y, h1, h2, h3, h4⟩ := hmove k
      refine ⟨f, y, h1, h2, fun P hP x => ?_, h4⟩
      have := (hred P fun b => T.Q.l.M • x b).symm.trans ((h3 P hP fun b => T.Q.l.M • x b).trans
        (congrArg (· * (y P).val) (hred P fun b => f (T.Q.l.M • x b))))
      refine Eq.trans (Matrix.ext fun b a => (map_nsmul (ρ P a) _ _).symm) (this.trans (congrArg (· * (y P).val)
        (Matrix.ext fun b a => (congrArg (ρ P a) (map_nsmul f _ _)).trans (map_nsmul (ρ P a) _ _)))))
  let y₀ : ∀ PP : Pl D.host.E, Matrix (Fin (Vc D i).rank) (Fin (Wc D i).rank) (kP PP) :=
    fun P => Matrix.of fun b a => ρ P a (d.pd • x₀ b)
  let φc : (Fin (Vc D i).rank → LevQc (T.Q.Dw ((i : ℕ) + 1)) d.l₂) → ℂ :=
    fun q => omegaFree R i Q ξR y₀ fun P => Matrix.of fun b a => ρ P a (qRep (q b))
  have hφ : ∀ x : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La, φc (fun b => Submodule.Quotient.mk (x b)) =
      omegaFree R i Q ξR y₀ fun P => Matrix.of fun b a => ρ P a (x b) := fun x =>
    readsOnly_omegaFree R i Q ξR y₀ _ _ fun P hP => Matrix.ext fun b a => by
      have h1 := rho_eq_zero T.Q.H.bar ρ hs (hle P (Finset.mem_union.1 hP)) hbb
        ((Submodule.Quotient.eq _).1 (GlobalTheory.DatumInverseCharacter.qRep_spec
          (Submodule.Quotient.mk (x b) : LevQc (T.Q.Dw ((i : ℕ) + 1)) d.l₂))) a
      rwa [map_sub, sub_eq_zero] at h1
  refine ⟨y₀, ∏ P ∈ Q, (((ξR P (u P))⁻¹ : ℂˣ) : ℂ), φc, fun P hP => ?_, ?_, ?_, ?_, ⟨e, he, fun x => ⟨hint x, ?_⟩⟩,
    fun P hP => ⟨hle P hP, hguard P hP⟩, fun P hP => ?_⟩
  · refine rank_eq T.Q.H.bar ρ hs (Mfr T.Q.l • ⊤) (fun x hx a => rho_eq_zero T.Q.H.bar ρ hs (hPg P hP) hbb hx a) (fun t => ?_) _ ?_
    · obtain ⟨x, hx⟩ := hon (Pi.single P t)
      exact ⟨x, fun a => by rw [hx P (Finset.mem_union_left _ hP), Pi.single_eq_same]⟩
    · refine eq_top_iff.2 (hadm.ge.trans (sup_le (Submodule.span_le.2 ?_) le_sup_right))
      rintro _ ⟨b, -, rfl⟩
      rw [hsplit (x₀ b)]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) (Submodule.smul_mem _ _ (hMmem _))
  · exact prod_mem fun P hP => by
      rw [← map_inv]
      exact res_mem (hres P hP) _ hdel _
  · rw [← Units.coe_prod]
    have : IsOfFinOrder (∏ P ∈ Q, (ξR P (u P))⁻¹) := Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one
      fun P _ => by
        haveI : Finite (kP P) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
        exact ((ξR P).isOfFinOrder (isOfFinOrder_of_finite _)).inv
    obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 this
    exact ⟨m, hm, by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]⟩
  · refine GlobalTheory.CoverTransform.hatC_eq_datum _ _ _ _ _ _ _ d hd ph ψ xJ hpin x₀ _ φc (fun z => ?_) fun x hx b => ?_
    · rw [hφ, ← hu z, omegaFree, if_pos, one_mul]
      · convert topDatum_congr Q ξR _ _ fun P hP => Matrix.ext fun b a => ?_
        rw [Matrix.of_apply, Matrix.of_apply, map_add, rho_eq_zero T.Q.H.bar ρ hs (hQI P hP) hbb (hpmem _), zero_add, map_nsmul,
          AddMonoidHom.nsmul_apply]
      · intro P hP
        ext b a
        rw [Matrix.of_apply, map_add, rho_eq_zero T.Q.H.bar ρ hs (hPg P hP) hbb (hMmem _), add_zero]
        rfl
    · rw [hφ, omegaFree] at hx
      have h1 : ∀ P ∈ R.Pg, (Matrix.of fun b a => ρ P a (x b)) = y₀ P := by
        by_contra h
        exact hx (by rw [if_neg h, zero_mul])
      rw [Mfr, hMb]
      refine mem_of_rho_eq_zero T.Q.H.bar ρ hs hbb Finset.subset_union_left hk0 _ fun P hP a => ?_
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrFun (h1 P hP) b) a
  · exact (hφ x).trans (congrArg _ (funext fun P => (hred P x).symm))
  · rw [Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (hle P hP (GlobalTheory.PinnedClassSum.natCast_mem_Mb _))
end GlobalTheory.CoverDatum
