-- Prove2me | solution 1 for UpperTheory.TP.W.normK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:51.153805+00:00
-- url     : https://prove2.me/submissions/f26746b9-4e9c-4820-a2b3-500b261b6c11

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_5e.hex_6d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepB_A
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_bd.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_InertOfKept
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_4e.hex_14.Thm_Formalism_L2_Col_HasBlocks_galois
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_AdLat_UnitRoot_norm_mem
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c1.hex_d5.Thm_GlobalTheory_DiffCoprimeP_not_le_differentIdeal_of_psiUnr
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_37.hex_03.Thm_GlobalTheory_FinWeil_ofPrimeValues_prime
import Theorems.hex_cf.hex_a9.Thm_GlobalTheory_FinWeil_sqrt_pow_nat
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_4e.hex_20.Thm_GlobalTheory_InertOfConj_unram
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnitaryCharacter_exists_move
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_WeilM_thetaLin_apply
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bd.hex_a5.Thm_GlobalTheory_formallyUnramified_ringOfIntegers_iff_differentIdeal_eq_top
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_69.hex_b4.Thm_PositivityTheory_ThKG_Tow_Pln_trace_cm
import Theorems.hex_b0.hex_81.Thm_PositivityTheory_ThKW_AutEtaA_sgOF_sgOF
import Theorems.hex_be.hex_8c.Thm_PositivityTheory_ThKW_IsRatF_mul
import Theorems.hex_4c.hex_d6.Thm_PositivityTheory_ThKW_IsScalarF_mul
import Theorems.hex_ee.hex_fe.Thm_PositivityTheory_ThKW_LatB_exists_move
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeilM.thetaLin_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKW.AutEtaA
namespace UpperTheory.TP.W
section FF
variable {k : Type} [Field k] [Finite k] {q : ℕ} [Fact q.Prime] [CharP k q]
private theorem two_ne (hq : q ≠ 2) : (2 : k) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
  have h2 := (CharP.cast_eq_zero_iff k q 2).1 h1
  exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)
private theorem pow_q_eq (hq : q ≠ 2) {s a : ℤ} (hs : (a : ZMod q) ^ (q / 2) = (s : ZMod q)) {y : k}
    (hy : y ^ 2 = (a : k)) : y ^ q = (s : k) * y := by
  have hodd : q = 2 * (q / 2) + 1 := by
    have := (Fact.out : q.Prime).eq_two_or_odd
    omega
  have h1 : (a : k) ^ (q / 2) = (s : k) := by
    have := congrArg (ZMod.castHom (dvd_refl q) k) hs
    simpa using this
  calc y ^ q = y ^ (2 * (q / 2) + 1) := by rw [← hodd]
    _ = (y ^ 2) ^ (q / 2) * y := by rw [pow_succ, pow_mul]
    _ = (s : k) * y := by rw [hy, h1]
private theorem pow_q_pow (hq : q ≠ 2) {s a : ℤ} (hs : (a : ZMod q) ^ (q / 2) = (s : ZMod q))
    (hs1 : s = 1 ∨ s = -1) {y : k} (hy : y ^ 2 = (a : k)) (j : ℕ) : y ^ (q ^ j) = (s : k) ^ j * y := by
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  have hsq : (s : k) ^ q = (s : k) := by
    rcases hs1 with rfl | rfl
    · simp
    · simpa using hodd.neg_one_pow (α := k)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, mul_pow, pow_q_eq hq hs hy, ← pow_mul, mul_comm j q, pow_mul, hsq, pow_succ]
    ring
private theorem even_of_neg (hq : q ≠ 2) {a : ℤ} (hs : (a : ZMod q) ^ (q / 2) = ((-1 : ℤ) : ZMod q))
    {y : k} (hy : y ^ 2 = (a : k)) (hy0 : y ≠ 0) {m : ℕ} (hc : Nat.card k = q ^ m) : Even m := by
  haveI := Fintype.ofFinite k
  have h1 := pow_q_pow hq hs (Or.inr rfl) hy m
  rw [← hc, Nat.card_eq_fintype_card, FiniteField.pow_card] at h1
  by_contra hm
  rw [Nat.not_even_iff_odd] at hm
  have h2 : (((-1 : ℤ) : k)) ^ m = -1 := by simpa using hm.neg_one_pow (α := k)
  rw [h2] at h1
  have h3 : (2 : k) * y = 0 := by linear_combination h1
  exact (mul_ne_zero (two_ne hq) hy0) h3
private theorem invol_data (hq : q ≠ 2) {s a : ℤ} (hs : (a : ZMod q) ^ (q / 2) = (s : ZMod q))
    (hs1 : s = 1 ∨ s = -1) {y : k} (hy : y ^ 2 = (a : k)) (hy0 : y ≠ 0) (τ : k →+* k)
    (hτ : ∀ z, τ (τ z) = z) (hτy : τ y = -y) {m : ℕ} (hc : Nat.card k = q ^ m) :
    s = -1 ∧ ∃ j, Odd j ∧ m = 2 * j := by
  letI : Algebra (ZMod q) k := ZMod.algebra k q
  let σ : k ≃ₐ[ZMod q] k := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom τ τ (RingHom.ext hτ) (RingHom.ext hτ))
    (fun x => by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      simp)
  have hσ : ∀ z, σ z = τ z := fun _ => rfl
  obtain ⟨⟨j, hj⟩, e⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod q) k).2 σ
  have ho := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod q) k
  simp only at e
  have h3 : ∀ z, σ z = z ^ (q ^ j) := fun z => by
    have h4 : σ z = (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) k ^ j) z := by rw [e]
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h4
    exact h4
  have h2 : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) k ^ (2 * j) = 1 := by
    rw [mul_comm, pow_mul, e]
    ext x
    exact hτ x
  have hdvd := orderOf_dvd_of_pow_eq_one h2
  rw [ho] at hdvd
  have hyy : (s : k) ^ j * y = -y := by
    rw [← pow_q_pow hq hs hs1 hy j, ← h3, hσ, hτy]
  have hsj : (s : k) ^ j = -1 := by
    have : ((s : k) ^ j + 1) * y = 0 := by linear_combination hyy
    have h5 := (mul_eq_zero.1 this).resolve_right hy0
    linear_combination h5
  have h21 : (1 : k) ≠ -1 := fun h => two_ne (k := k) hq (by linear_combination h)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact h21 (by simpa using hsj)
  have hn : Module.finrank (ZMod q) k = 2 * j := by
    obtain ⟨c, hc'⟩ := hdvd
    have : c = 1 := by
      rcases c with _ | _ | c
      · omega
      · rfl
      · nlinarith
    rw [hc', this, mul_one]
  have hcard : Nat.card k = q ^ (2 * j) := by
    rw [← hn, Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]
  have hm : m = 2 * j := by
    rw [hc] at hcard
    exact Nat.pow_right_injective (Fact.out : q.Prime).two_le hcard
  rcases hs1 with rfl | rfl
  · exfalso
    apply h21
    simpa using hsj
  · refine ⟨rfl, j, ?_, hm⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have h6 := hodd.neg_one_pow (α := k)
    have h7 : ((-1 : ℤ) : k) = -1 := by simp
    rw [h7, h6] at hsj
    exact h21 hsj
end FF
section Arith
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
private theorem sg_neg (h : IsCMExt F E σ) {y : 𝓞 E} {a : ℕ} (ha : 0 < a) (hy : y ^ 2 = -(a : 𝓞 E)) :
    sgOF σ y = -y := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  apply RingOfIntegers.ext
  apply τ.injective
  have h1 : (τ (y : E)) ^ 2 = -(a : ℂ) := by
    have := congrArg (fun t : 𝓞 E => τ (t : E)) hy
    simpa using this
  show τ (σ (y : E)) = τ (((-y : 𝓞 E)) : E)
  rw [h.2.2.2]
  have e : τ (((-y : 𝓞 E)) : E) = -τ (y : E) := by simp
  rw [e]
  generalize τ (y : E) = z at h1
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h1
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
    Complex.natCast_im, neg_zero] at him hre
  have hz : z.re = 0 := by
    by_contra hz
    have h0 : z.im = 0 := by
      have : z.re * z.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hz
    rw [h0] at hre
    nlinarith [mul_self_nonneg z.re]
  apply Complex.ext <;> simp [hz]
private theorem norm_mem (h : IsCMExt F E σ) (x : 𝓞 E) :
    ∃ c : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) c = x * sgOF σ x := by
  have hz : σ ((x : E) * σ x) = (x : E) * σ x := by
    rw [map_mul, GlobalTheory.SplitDetCharF.sig_invol h, mul_comm]
  have ht := PositivityTheory.ThKG.Tow.Pln.trace_cm h ((x : E) * σ x)
  rw [hz] at ht
  have e : algebraMap F E (Algebra.trace F E ((x : E) * σ x) / 2) = (x : E) * σ x := by
    rw [map_div₀, ht, map_ofNat]
    ring
  have hint : IsIntegral ℤ (Algebra.trace F E ((x : E) * σ x) / 2) := by
    rw [← isIntegral_algebraMap_iff (algebraMap F E).injective, e]
    exact RingOfIntegers.isIntegral_coe (x * sgOF σ x)
  exact ⟨⟨_, hint⟩, RingOfIntegers.ext e⟩
private theorem not_le_sq {A : Type} [CommRing A] [Algebra A (𝓞 E)] [Algebra.EssFiniteType A (𝓞 E)]
    (w : HeightOneSpectrum (𝓞 E)) (hu : Algebra.IsUnramifiedAt A w.asIdeal) :
    ¬ (w.asIdeal.under A).map (algebraMap A (𝓞 E)) ≤ w.asIdeal ^ 2 := by
  haveI := w.isPrime
  have hle : (w.asIdeal.under A).map (algebraMap A (𝓞 E)) ≤ w.asIdeal := Ideal.map_comap_le
  have h1 : Ideal.ramificationIdx' (w.asIdeal.under A) w.asIdeal = 1 := by
    letI := Localization.AtPrime.algebraOfLiesOver (w.asIdeal.under A) w.asIdeal
    exact (Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff w.ne_bot hle).2
      ((Algebra.isUnramifiedAt_iff_map_eq A (w.asIdeal.under A) w.asIdeal).1 hu).2
  exact fun h => (Ideal.ramificationIdx_ne_one_iff hle).2 h h1
private theorem inert_of_kept (h : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) (hk : Fx σ w) : Formalism.UG.IsInertAt F E (w.under (𝓞 F)) w := by
  classical
  haveI := w.isPrime
  set v := w.under (𝓞 F) with hv
  have hva : v.asIdeal = w.asIdeal.under (𝓞 F) := rfl
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := FaithfulSMul.algebraMap_injective _ _
  unfold Formalism.UG.IsInertAt
  have hle : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ w.asIdeal := Ideal.map_comap_le
  have h2 : ¬ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ w.asIdeal ^ 2 := not_le_sq w inferInstance
  set I := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal with hI
  have hI0 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.map_eq_bot_iff_of_injective hinj]
    exact v.ne_bot
  have hfac : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors I, p = w.asIdeal := by
    intro p hp
    obtain ⟨hpp, hpl⟩ := (Ideal.mem_normalizedFactors_iff hI0).1 hp
    have hp0 : p ≠ ⊥ := fun h0 => hI0 (le_bot_iff.1 (h0 ▸ hpl))
    have hcp : p.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal :=
      (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hpp.ne_top) (Ideal.map_le_iff_le_comap.1 hpl)).symm
    refine (hpp.isMaximal hp0).eq_of_le w.isPrime.ne_top fun x hx => ?_
    obtain ⟨c, hc⟩ := norm_mem h x
    have h3 : c ∈ p.comap (algebraMap (𝓞 F) (𝓞 E)) := by
      rw [Ideal.mem_comap, hc]
      exact p.mul_mem_right _ hx
    rw [hcp, hva, Ideal.under, Ideal.mem_comap, hc] at h3
    rcases w.isPrime.mem_or_mem h3 with h4 | h4
    · exact h4
    · have := hk _ h4
      rwa [sgOF_sgOF h] at this
  obtain ⟨n, hn⟩ : ∃ n, I = w.asIdeal ^ n := by
    refine ⟨Multiset.card (UniqueFactorizationMonoid.normalizedFactors I), ?_⟩
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [Multiset.eq_replicate_card.2 hfac, Multiset.prod_replicate, Multiset.card_replicate]
  rcases n with _ | _ | n
  · exfalso
    rw [hn, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact w.isPrime.ne_top hle
  · simpa using hn
  · exfalso
    exact h2 (hn.le.trans (Ideal.pow_le_pow_right (by omega)))
private theorem unram_int {B : Base F E} (hG : GoodK σ B) (w : HeightOneSpectrum (𝓞 E)) (hk : Fx σ w) :
    (2 : 𝓞 F) ∉ (w.under (𝓞 F)).asIdeal ∧ Algebra.IsUnramifiedAt ℤ w.asIdeal := by
  haveI := hG.unram
  haveI := w.isPrime
  have hin := hG.inert _ w (inert_of_kept hG.cm hG.unram w hk)
  refine ⟨hin.1, ?_⟩
  have hnF := GlobalTheory.DiffCoprimeP.not_le_differentIdeal_of_psiUnr hG.std _ hin.2.2
  have hfu : Algebra.FormallyUnramified (𝓞 F) (𝓞 E) := inferInstance
  have hEq : differentIdeal ℤ (𝓞 E) = (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E),
      (GlobalTheory.formallyUnramified_ringOfIntegers_iff_differentIdeal_eq_top F E).1 hfu, Ideal.top_mul]
  refine not_dvd_differentIdeal_iff.1 fun hd => hnF ?_
  rw [Ideal.dvd_iff_le, hEq, Ideal.map_le_iff_le_comap] at hd
  exact hd
private theorem not_mem_sq (w : HeightOneSpectrum (𝓞 E)) (hu : Algebra.IsUnramifiedAt ℤ w.asIdeal) {q : ℕ}
    (hq : q.Prime) (hqw : (q : 𝓞 E) ∈ w.asIdeal) : (q : 𝓞 E) ∉ w.asIdeal ^ 2 := by
  intro hmem
  haveI := w.isPrime
  apply not_le_sq (A := ℤ) w hu
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hq).irreducible
  have hu' : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} :=
    (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap]
      simpa using hqw)).symm
  rw [hu', Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa using hmem
private theorem not_dvd_of {a : ℕ} (hsq : Squarefree a) {y : 𝓞 E} (hy : y ^ 2 = -(a : 𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) {q : ℕ} (hq : q.Prime) (hqw : (q : 𝓞 E) ∈ w.asIdeal)
    (hn : (q : 𝓞 E) ∉ w.asIdeal ^ 2) : ¬ q ∣ a := by
  rintro ⟨c, rfl⟩
  have hc : ¬ q ∣ c := fun ⟨e, he⟩ => hq.not_isUnit (hsq q ⟨e, by rw [he]; ring⟩)
  have hcop := (Nat.Prime.coprime_iff_not_dvd hq).2 hc
  obtain ⟨u, t, hut⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hyw : y ∈ w.asIdeal := by
    have : y ^ 2 ∈ w.asIdeal := by
      rw [hy, Nat.cast_mul]
      exact neg_mem (w.asIdeal.mul_mem_right _ hqw)
    exact w.isPrime.mem_of_pow_mem 2 this
  have h1 : (u : 𝓞 E) * q + t * c = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) hut
  have h2 : (q : 𝓞 E) = (u : 𝓞 E) * (q * q) - t * y ^ 2 := by
    rw [hy]
    push_cast
    linear_combination (-(q : 𝓞 E)) * h1
  apply hn
  rw [h2, pow_two]
  refine sub_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hqw hqw)) (Ideal.mul_mem_left _ _ ?_)
  rw [pow_two]
  exact Ideal.mul_mem_mul hyw hyw
private theorem charP_res (P : Ideal (𝓞 E)) [hP : P.IsMaximal] [Finite (𝓞 E ⧸ P)] {q : ℕ} (hq : q.Prime)
    (hqP : (q : 𝓞 E) ∈ P) : letI := Ideal.Quotient.field P; CharP (𝓞 E ⧸ P) q := by
  letI := Ideal.Quotient.field P
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 E ⧸ P)
  have hpp := CharP.char_is_prime (𝓞 E ⧸ P) p
  have h0 : ((q : ℕ) : 𝓞 E ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hqP
    simpa using this
  have h1 := (CharP.cast_eq_zero_iff _ p q).1 h0
  have h2 := (Nat.prime_dvd_prime_iff_eq hpp hq).1 h1
  exact h2 ▸ hp
private theorem res_card (P : Ideal (𝓞 E)) [hP : P.IsMaximal] [Finite (𝓞 E ⧸ P)] {q : ℕ} (hq : q.Prime)
    (hqP : (q : 𝓞 E) ∈ P) : ∃ m, Nat.card (𝓞 E ⧸ P) = q ^ m := by
  letI := Ideal.Quotient.field P
  haveI := charP_res P hq hqP
  haveI := Fintype.ofFinite (𝓞 E ⧸ P)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 E ⧸ P) q
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩
private theorem res_prime (P : Ideal (𝓞 E)) [hP : P.IsMaximal] [Finite (𝓞 E ⧸ P)] :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 E) ∈ P := by
  letI := Ideal.Quotient.field P
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 E ⧸ P)
  refine ⟨p, CharP.char_is_prime (𝓞 E ⧸ P) p, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  simpa using CharP.cast_eq_zero (𝓞 E ⧸ P) p
private theorem res_root {a : ℕ} {y : 𝓞 E} (hy : y ^ 2 = -(a : 𝓞 E)) (P : Ideal (𝓞 E)) [hP : P.IsMaximal]
    [Finite (𝓞 E ⧸ P)] {q : ℕ} (hq : q.Prime) (hqP : (q : 𝓞 E) ∈ P) (hnd : ¬ q ∣ a) :
    letI := Ideal.Quotient.field P
    (Ideal.Quotient.mk P y) ^ 2 = ((-(a : ℤ) : ℤ) : 𝓞 E ⧸ P) ∧ Ideal.Quotient.mk P y ≠ 0 := by
  letI := Ideal.Quotient.field P
  haveI := charP_res P hq hqP
  have h1 : (Ideal.Quotient.mk P y) ^ 2 = ((-(a : ℤ) : ℤ) : 𝓞 E ⧸ P) := by
    have := congrArg (Ideal.Quotient.mk P) hy
    simpa using this
  refine ⟨h1, fun h0 => hnd ?_⟩
  rw [h0] at h1
  have h2 : ((a : ℕ) : 𝓞 E ⧸ P) = 0 := by
    have : ((a : ℕ) : 𝓞 E ⧸ P) = -((-(a : ℤ) : ℤ) : 𝓞 E ⧸ P) := by simp
    rw [this, ← h1]
    simp
  exact (CharP.cast_eq_zero_iff _ q a).1 h2
private theorem kept_deg {B : Base F E} (hG : GoodK σ B) {a : ℕ} (hsq : Squarefree a) {y : 𝓞 E}
    (hs' : sgOF σ y = -y) (hy : y ^ 2 = -(a : 𝓞 E)) (P : Ideal (𝓞 E)) [hP : P.IsMaximal]
    [Finite (𝓞 E ⧸ P)] {q m : ℕ} (hq : q.Prime) (hqP : (q : 𝓞 E) ∈ P) (hc : Nat.card (𝓞 E ⧸ P) = q ^ m)
    (hk : ∀ r ∈ P, sgOF σ r ∈ P) :
    q ≠ 2 ∧ ¬ q ∣ a ∧ ((-(a : ℤ) : ℤ) : ZMod q) ^ (q / 2) = ((-1 : ℤ) : ZMod q) ∧ ∃ j, Odd j ∧ m = 2 * j := by
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField _)
  let w : HeightOneSpectrum (𝓞 E) := ⟨P, hP.isPrime, hP0⟩
  obtain ⟨h2F, hu⟩ := unram_int hG w hk
  have h2 : q ≠ 2 := by
    rintro rfl
    apply h2F
    show (2 : 𝓞 F) ∈ P.comap (algebraMap (𝓞 F) (𝓞 E))
    rw [Ideal.mem_comap, map_ofNat]
    simpa using hqP
  have hnd := not_dvd_of hsq hy w hq hqP (not_mem_sq w hu hq hqP)
  haveI : Fact q.Prime := ⟨hq⟩
  letI := Ideal.Quotient.field P
  haveI := charP_res P hq hqP
  have ha0 : ((-(a : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    apply hnd
    have : ((a : ℕ) : ZMod q) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff a q).1 this
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((-(a : ℤ) : ℤ) : ZMod q) ^ (q / 2) = (s : ZMod q) := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one q ha0 with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  obtain ⟨hyb, hy0⟩ := res_root hy P hq hqP hnd
  let τ : (𝓞 E ⧸ P) →+* (𝓞 E ⧸ P) := Ideal.quotientMap P (sgOF σ) (fun r hr => hk r hr)
  have hτm : ∀ r, τ (Ideal.Quotient.mk P r) = Ideal.Quotient.mk P (sgOF σ r) := fun r => Ideal.quotientMap_mk
  have hτ : ∀ z, τ (τ z) = z := fun z => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hτm, hτm, sgOF_sgOF hG.cm]
  have hτy : τ (Ideal.Quotient.mk P y) = -Ideal.Quotient.mk P y := by
    rw [hτm, hs', map_neg]
  obtain ⟨rfl, hj⟩ := invol_data h2 hs hs1 hyb hy0 τ hτ hτy hc
  exact ⟨h2, hnd, hs, hj⟩
private theorem even_deg {a : ℕ} {y : 𝓞 E} (hy : y ^ 2 = -(a : 𝓞 E)) (P : Ideal (𝓞 E)) [hP : P.IsMaximal]
    [Finite (𝓞 E ⧸ P)] {q m : ℕ} (hq : q.Prime) (hqP : (q : 𝓞 E) ∈ P) (hc : Nat.card (𝓞 E ⧸ P) = q ^ m)
    (h2 : q ≠ 2) (hnd : ¬ q ∣ a) (hs : ((-(a : ℤ) : ℤ) : ZMod q) ^ (q / 2) = ((-1 : ℤ) : ZMod q)) : Even m := by
  haveI : Fact q.Prime := ⟨hq⟩
  letI := Ideal.Quotient.field P
  haveI := charP_res P hq hqP
  obtain ⟨hyb, hy0⟩ := res_root hy P hq hqP hnd
  exact even_of_neg h2 hs hyb hy0 hc
end Arith
end UpperTheory.TP.W
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKW.AutEtaA
open UpperTheory UpperTheory.TP UpperTheory.TP.W
namespace UpperTheory.TP.W
theorem _root_.solution : NormK := by
  intro F E _ _ _ _ _ σ B hG
  classical
  obtain ⟨x, d, hd, hx⟩ := hG.galois
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hd
  have hbE : (b : E) ≠ 0 := by exact_mod_cast hb.ne'
  have hz : (x / b) ^ 2 = -(a : E) := by
    rw [div_pow, hx, ← hab]
    push_cast
    field_simp
  have hint : IsIntegral ℤ (x / b) := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    have : -(a : E) = algebraMap ℤ E (-(a : ℤ)) := by simp
    rw [hz, this]
    exact isIntegral_algebraMap
  obtain ⟨y, hye⟩ : ∃ y : 𝓞 E, (y : E) = x / b := ⟨⟨x / b, hint⟩, rfl⟩
  have hy : y ^ 2 = -(a : 𝓞 E) := RingOfIntegers.ext (by simpa [hye] using hz)
  have hs' : sgOF σ y = -y := sg_neg hG.cm ha hy
  let S : ℕ → Prop := fun q => ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ Finite (𝓞 E ⧸ P) ∧ (q : 𝓞 E) ∈ P ∧
    ∀ r ∈ P, sgOF σ r ∈ P
  let u : ℕ → ℂ := fun q => (Real.sqrt q : ℂ) * if S q then Complex.I else 1
  have hne : ∀ n, n ≠ 0 → ofPrimeValues u n ≠ 0 := fun n => by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime q hq =>
      intro _
      rw [ofPrimeValues_prime u hq]
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hq.pos)).ne'
      · split_ifs
        · exact Complex.I_ne_zero
        · exact one_ne_zero
    | mul a b ha hb =>
      intro h
      rw [map_mul]
      exact mul_ne_zero (ha (left_ne_zero_of_mul h)) (hb (right_ne_zero_of_mul h))
  have hsqr : ∀ n : ℕ, ((Real.sqrt n : ℝ) : ℂ) ^ 2 = n := fun n => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  refine ⟨ofPrimeValues u, hne, fun P hP hfin => ?_⟩
  obtain ⟨q, hq, hqP⟩ := res_prime P
  obtain ⟨m, hc⟩ := res_card P hq hqP
  have hl : ofPrimeValues u (q ^ m) = u q ^ m := by rw [map_pow, ofPrimeValues_prime u hq]
  by_cases hS : S q
  · have hu2 : u q ^ 2 = -(q : ℂ) := by
      simp only [u, if_pos hS, mul_pow, hsqr, Complex.I_sq]
      ring
    obtain ⟨P₀, hP₀, hf₀, hq₀, hk₀⟩ := hS
    obtain ⟨m₀, hc₀⟩ := res_card P₀ hq hq₀
    obtain ⟨h2, hnd, hs, -⟩ := kept_deg hG hsq hs' hy P₀ hq hq₀ hc₀ hk₀
    have hev := even_deg hy P hq hqP hc h2 hnd hs
    refine ⟨?_, fun hk => ⟨?_, PositivityTheory.ThKW.LatB.exists_move hG.cm hG.unram hP⟩⟩
    · rw [hc, hl, ← pow_mul, mul_comm, pow_mul, hu2, hev.neg_pow]
      push_cast
      rfl
    · obtain ⟨-, -, -, j, hj, hm⟩ := kept_deg hG hsq hs' hy P hq hqP hc hk
      rw [hc, hl, ← sqrt_pow_nat, hm, pow_mul, pow_mul, hu2, hsqr, hj.neg_pow]
  · have hu1 : u q = (Real.sqrt q : ℂ) := by simp only [u, if_neg hS, mul_one]
    rw [hc, hl, hu1, sqrt_pow_nat]
    exact ⟨hsqr _, fun hk => absurd ⟨P, hP, hfin, hqP, hk⟩ hS⟩
end UpperTheory.TP.W
