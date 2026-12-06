-- Prove2me | solution 1 for UpperTheory.V.U3.model_of_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:01.281144+00:00
-- url     : https://prove2.me/submissions/cfad2aa7-8d0b-48b8-9b78-aee2d4021df9

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RhoKApply
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_b9.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsTorusTwistEqLocalPointOfWeightedPres
import Definitions.hex_bb.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDualNumberPointOfPointDerivationVanishing
import Definitions.hex_9f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsBasePointDerivationOfWeightHomogeneous
import Definitions.hex_de.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsPointDerivationEmbEntryEqSmulMatEntry
import Definitions.hex_eb.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsSpanEntMonApproxOfMemWtPart
import Definitions.hex_34.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsOriginAndChartOfIsLocPres
import Definitions.hex_87.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsSurjectionUnivNormCondKerSpanNEq
import Definitions.hex_27.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsEqnsOfWeightedGenerators
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_3f.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerGen
import Definitions.hex_2c.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogSpan
import Definitions.hex_f7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_IsWRing
import Definitions.hex_28.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartAdd
import Definitions.hex_5c.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartGr
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_c1.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelOfPres
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_6e.hex_61.Thm_UpperTheory_V_Alg_chart_add
import Theorems.hex_0b.hex_ee.Thm_UpperTheory_V_Alg_chart_gr
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_55.hex_6e.Thm_UpperTheory_V_Alg_co_quot
import Theorems.hex_6a.hex_fe.Thm_UpperTheory_V_Alg_homog_span
import Theorems.hex_a4.hex_ba.Thm_UpperTheory_V_Alg_isWRing
import Theorems.hex_96.hex_66.Thm_UpperTheory_V_Alg_ker_gen
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult
import Theorems.hex_5f.hex_7f.Thm_UpperTheory_V_U3_Mop_base_coord
import Theorems.hex_2b.hex_d4.Thm_UpperTheory_V_U3_Mop_blockWeight_sub_mem_Icc
import Theorems.hex_f4.hex_ca.Thm_UpperTheory_V_U3_Mop_emb_push
import Theorems.hex_3c.hex_1b.Thm_UpperTheory_V_U3_Mop_mat_eq_emb
import Theorems.hex_c6.hex_15.Thm_UpperTheory_V_U3_Mop_mem_max_of_zero
import Theorems.hex_06.hex_17.Thm_UpperTheory_V_U3_Mop_origin_of
import Theorems.hex_d0.hex_26.Thm_UpperTheory_V_U3_baseRepGL3_normalised_of_psi_eq_one
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_5e.hex_86.Thm_UpperTheory_exists_base_pointDerivation_of_weight_homogeneous
import Theorems.hex_6d.hex_87.Thm_UpperTheory_exists_dualNumber_point_of_pointDerivation_vanishing
import Theorems.hex_80.hex_cf.Thm_UpperTheory_exists_eqns_of_weighted_generators
import Theorems.hex_b6.hex_0f.Thm_UpperTheory_exists_origin_and_chart_of_isLocPres
import Theorems.hex_88.hex_82.Thm_UpperTheory_exists_pointDerivation_emb_entry_eq_smul_mat_entry
import Theorems.hex_9b.hex_4d.Thm_UpperTheory_exists_span_entMon_approx_of_mem_wtPart
import Theorems.hex_72.hex_73.Thm_UpperTheory_exists_surjection_univ_normCond_ker_span_nEq
import Theorems.hex_14.hex_c5.Thm_UpperTheory_exists_torus_twist_eq_localPoint_of_weightedPres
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
private theorem mop_rename_mem {O : Type} [CommRing O] {X : Type} [AddCommGroup X] {σ τ : Type} [Finite σ]
    (u : σ → τ) (wt : τ → X) (ws : σ → X) (h : ∀ s, wt (u s) = ws s) {j : X} {g : MvPowerSeries σ O}
    (hg : g ∈ wtPart O ws j) : MvPowerSeries.rename u g ∈ wtPart O wt j := fun n hn => by
  rw [MvPowerSeries.coeff_rename]
  refine Finset.sum_eq_zero fun d hd => hg d fun hj => hn ?_
  have hd' : Finsupp.mapDomain u d = n := by simpa using hd
  rw [← hd', ← hj, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by rw [add_smul])]
  simp [h]
private theorem mop_homog {O : Type} [CommRing O] {X : Type} [AddCommGroup X] {σ : Type} [Fintype σ]
    (wt : σ → X) {κ : Type} [Finite κ] (g : κ → MvPowerSeries σ O) (c : κ → X)
    (hg : ∀ i, g i ∈ wtPart O wt (c i)) : IsHomog O wt (Ideal.span (Set.range g)) := by
  have hp : ∀ i, g i ∈ (WPres.free O wt).part (c i) := fun i => ⟨g i, hg i, rfl⟩
  exact (homog_span O _ X (WPres.free O wt) κ (fun i => ⟨g i, (WPres.free O wt).part_le_A (hp i)⟩) c hp).1
private theorem mop_cover {O Bl B S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing Bl] [Algebra O Bl] [CommRing B] [Algebra O B] [CommRing S]
    [Algebra O S] [Nontrivial S] (WB : WPres O ℤ Bl) (i : Bl →ₐ[O] B) (W : WPres O ℤ B) {τ κ κ' : Type}
    (e : WB.σ ⊕ τ ≃ W.σ) (f : κ → MvPowerSeries W.σ O) (wf : κ → ℤ) (hrel : IsRelPres WB i W e f wf)
    (p : B →ₐ[O] S) (hp : Function.Surjective p) (n : κ' → B) (wn : κ' → ℤ) (hn : ∀ k, n k ∈ W.part (wn k))
    (hk : RingHom.ker p = Ideal.span (Set.range n)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : IsCO O R) (WA : WPres O ℤ R) (ε : WB.σ ⊕ τ ≃ WA.σ)
      (qh : R →ₐ[O] S) (g : κ ⊕ κ' → WA.A),
      (∀ s, WA.wt (ε s) = W.wt (e s)) ∧ (∀ s, qh (WA.z (ε s)) = p (W.z (e s))) ∧
      RingHom.ker WA.π = (RingHom.ker WB.π).map (MvPowerSeries.rename fun s => ε (.inl s)) ∧
      Function.Surjective qh ∧ (∀ k, g k ∈ WA.gr (Sum.elim wf wn k)) ∧
      RingHom.ker qh = Ideal.span (Set.range fun k => (g k : R)) ∧
      ∀ j, ∀ y ∈ W.part j, ∃ y' ∈ WA.part j, qh y' = p y := by
  obtain ⟨he1, -, hf, hker⟩ := hrel
  set J : Ideal (MvPowerSeries W.σ O) := (RingHom.ker WB.π).map (MvPowerSeries.rename fun s => e (.inl s)) with hJ
  have hJh : IsHomog O W.wt J := by
    obtain ⟨k, f0, c0, hf0, h0⟩ := ker_gen O ℤ WB.σ WB.wt _ WB.homog
    rw [hJ, h0, Ideal.map_span, ← Set.range_comp]
    exact mop_homog W.wt _ c0 fun t => mop_rename_mem _ W.wt WB.wt he1 (hf0 t)
  have hle : ∀ F ∈ J, (p.comp W.π) F = 0 := fun F hF => by
    have : W.π F = 0 := (hker ▸ Ideal.mem_sup_left hF : F ∈ RingHom.ker W.π)
    rw [AlgHom.comp_apply, this, map_zero]
  let qh : (MvPowerSeries W.σ O ⧸ J) →ₐ[O] S := Ideal.Quotient.liftₐ J (p.comp W.π) hle
  have hqh : ∀ F, qh (Ideal.Quotient.mk J F) = p (W.π F) := fun _ => rfl
  haveI : Nontrivial (MvPowerSeries W.σ O ⧸ J) := qh.toRingHom.domain_nontrivial
  haveI := co_mvps O O W.σ
  haveI : IsCO O (MvPowerSeries W.σ O ⧸ J) :=
    co_quot O _ _ (Ideal.Quotient.mkₐ O J) (Ideal.Quotient.mkₐ_surjective O J)
  have hkm : RingHom.ker (Ideal.Quotient.mkₐ O J) = J := Ideal.Quotient.mkₐ_ker O J
  let WA : WPres O ℤ (MvPowerSeries W.σ O ⧸ J) :=
    { σ := W.σ, wt := W.wt, π := Ideal.Quotient.mkₐ O J, surj := Ideal.Quotient.mkₐ_surjective O J
      homog := by rw [hkm]; exact hJh }
  choose N hN hN' using hn
  have hG : ∀ k : κ ⊕ κ', Sum.elim f N k ∈ wtPart O W.wt (Sum.elim wf wn k) := by
    rintro (k | k)
    · exact hf k
    · exact hN k
  have hG' : ∀ k : κ ⊕ κ', Ideal.Quotient.mk J (Sum.elim f N k) ∈ WA.part (Sum.elim wf wn k) :=
    fun k => ⟨_, hG k, rfl⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, WA, e, qh, fun k => ⟨_, WA.part_le_A (hG' k)⟩,
    fun _ => rfl, fun _ => rfl, hkm, ?_, hG', ?_, ?_⟩
  · intro y
    obtain ⟨y, rfl⟩ := hp y
    obtain ⟨F, rfl⟩ := W.surj y
    exact ⟨_, hqh F⟩
  · refine le_antisymm (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : W.π F ∈ (Ideal.span (Set.range N)).map W.π := by
        have h2 : W.π ∘ N = n := funext hN'
        rw [Ideal.map_span, ← Set.range_comp, h2, ← hk]
        exact hy
      obtain ⟨G, hG1, hG2⟩ := (Ideal.mem_map_iff_of_surjective _ W.surj).1 h1
      have h3 : F - G ∈ J ⊔ Ideal.span (Set.range f) := by
        rw [← hker, RingHom.mem_ker, map_sub, hG2, sub_self]
      have h4 : (J ⊔ Ideal.span (Set.range f)) ⊔ Ideal.span (Set.range N) ≤
          (Ideal.span (Set.range fun k => Ideal.Quotient.mk J (Sum.elim f N k))).comap (Ideal.Quotient.mk J) := by
        refine sup_le (sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
        · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hy]
          exact zero_mem _
        · rintro _ ⟨k, rfl⟩
          exact Ideal.subset_span ⟨.inl k, rfl⟩
        · rintro _ ⟨k, rfl⟩
          exact Ideal.subset_span ⟨.inr k, rfl⟩
      have h5 := h4 (Ideal.add_mem _ (Ideal.mem_sup_left h3) (Ideal.mem_sup_right hG1))
      rw [sub_add_cancel] at h5
      exact h5
    · rintro _ ⟨k | k, rfl⟩
      · have : W.π (f k) = 0 :=
          (hker ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩) : f k ∈ RingHom.ker W.π)
        show p (W.π (f k)) = 0
        rw [this, map_zero]
      · have : n k ∈ RingHom.ker p := hk ▸ Ideal.subset_span ⟨k, rfl⟩
        rw [← hN' k] at this
        exact this
  · rintro j _ ⟨F, hF, rfl⟩
    exact ⟨Ideal.Quotient.mk J F, ⟨F, hF, rfl⟩, rfl⟩
private theorem mop_card {α β : Type} [Finite α] [Finite β] (a : α → ℤ) (b : β → ℤ) (j : ℤ) :
    Nat.card {i // Sum.elim a b i = j} = Nat.card {i // a i = j} + Nat.card {i // b i = j} := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl
private theorem mop_nWt : Nat.card {i // nWt i = -1} = 2 ∧ Nat.card {i // nWt i = -2} = 1 ∧
    Nat.card {i // nWt i = 1} = 2 ∧ Nat.card {i // nWt i = 2} = 1 ∧ Nat.card {i // nWt i = 0} = 2 := by
  simp only [Nat.card_eq_fintype_card]
  decide
private theorem mop_mat_mem {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {r : G →* GG 3 R}
    {W : WPres O ℤ R} (h : EntHomog r W) (g : G) (a b : Fin 3) : (r g).mat a b ∈ W.part (wt a b) := by
  rw [mat_eq_emb]
  exact add_mem (h g (.inl a) (.inl b)) (h g (.inl a) (.inr b))
private theorem mop_nEq_mem {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {r : G →* GG 3 R}
    {W : WPres O ℤ R} (h : EntHomog r W) (c g₁ : G) (k : Fin 8) : nEq c g₁ r k ∈ W.part (nWt k) := by
  have h1 : (1 : R) ∈ W.part 0 := SetLike.GradedOne.one_mem
  have hm := mop_mat_mem h
  fin_cases k
  · exact sub_mem (hm c 0 0) h1
  · exact sub_mem (hm c 1 1) h1
  · exact hm c 0 1
  · exact hm c 1 0
  · exact hm c 0 2
  · exact hm c 2 0
  · exact sub_mem (hm g₁ 0 1) (hm _ 0 1)
  · exact sub_mem (hm g₁ 1 0) (hm _ 1 0)
private theorem mop_der_coord {O : Type} [CommRing O] (s : ℤˣ) (t : Oˣ) (a b : Fin 3 ⊕ Fin 3) :
    ∃ (u : O) (a' b' : Fin 3), wt a' b' = wt6 a - wt6 b ∧
      ∀ {R Q : Type} [CommRing R] [Algebra O R] [AddCommGroup Q] [Module O Q] (x : R →ₐ[O] O), ∀ D ∈ PtDer x Q,
        ∀ y : GG 3 R, GG.map (x : R →+* O) y = ⟨tor O t, s⟩ → ∀ c : O,
          D (emb y a b - algebraMap O R c) = u • D (y.mat a' b') := by
  obtain ⟨u, a', b', h1, h2⟩ := UpperTheory.exists_pointDerivation_emb_entry_eq_smul_mat_entry s t a b
  refine ⟨u, a', b', h1, fun x D hD y hy c => ?_⟩
  have h3 : D 1 = 0 := by simpa using hD 1 1
  rw [map_sub, h2 x D hD y hy, Algebra.algebraMap_eq_smul_one, map_smul, h3, smul_zero, sub_zero]
private theorem mop_main {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] {K : Type} [NormedField K] [Algebra O K]
    (hpts : ∀ {R S : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing S] [Algebra O S] [IsCO O S]
      (W : WPres O ℤ R) (h : W.HasOrigin) (qh : R →ₐ[O] S), Function.Surjective qh → ∀ {κ : Type} (g : κ → W.A) (w : κ → ℤ), (∀ i, g i ∈ W.gr (w i)) →
      RingHom.ker qh = Ideal.span (Set.range fun i => (g i : R)) → M2 W.gr (Ideal.span (Set.range g)) →
      ∀ ξ : W.A →ₐ[O] K, OnS (Ideal.span (Set.range g)) ξ →
        ∃ (t : Kˣ) (f : S →ₐ[O] K), IsLocPt f ∧ act W.gr (tz t) ξ = f.comp (qh.comp W.A.val))
    (hder : ∀ {R S : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing S] [Algebra O S] [IsCO O S]
      (W : WPres O ℤ R) (h : W.HasOrigin) (qh : R →ₐ[O] S), Function.Surjective qh → ∀ {κ : Type} (g : κ → W.A) (w : κ → ℤ), (∀ i, g i ∈ W.gr (w i)) →
      RingHom.ker qh = Ideal.span (Set.range fun i => (g i : R)) → M2 W.gr (Ideal.span (Set.range g)) →
      ∀ f : S →ₐ[O] K, IsLocPt f → ∀ D ∈ PtDer (f.comp (qh.comp W.A.val)) K, (∀ y ∈ Ideal.span (Set.range g), D y = 0) →
        ∃ F : S →ₐ[O] DualNumber K, dualFst F = f ∧ ∀ y : W.A, (F (qh y)).snd = D y)
    {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
    {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
    {U : Univ (GCond.noCondition O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁)
    (B : Univ (BoxCond N ι hι U I)) (WB : WPres O ℤ (U.R ⧸ I)) (hM : Marks η Ψ cc g₁) (hL : LocGood U I)
    (hΨ : CharCont Ψ) (hN : ∀ g ∈ N, r0 η Ψ g = 1) (hWB : IsLocPres U I WB) (hbox : BoxPres B WB) :
    Nonempty (Model S K) := by
  classical
  obtain ⟨W, i, τ, κ, _, _, e, f, wf, hrel, hi, hcoord, hent, hcount⟩ := hbox
  obtain ⟨x, τ₀, _, w, φ, hx, hφ, hdim⟩ := hL.chart
  obtain ⟨hB, hBx, φb, hφb⟩ := UpperTheory.exists_origin_and_chart_of_isLocPres U I x w φ WB hx hφ hWB
  obtain ⟨p, hp, hpr, hpk⟩ := UpperTheory.exists_surjection_univ_normCond_ker_span_nEq cc g₁ B S hM.csq hM.ηc
  have hIx : I ≤ RingHom.ker x := fun y hy => by
    rw [← hBx]
    show WB.origin hB (Ideal.Quotient.mk I y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]
  obtain ⟨x₀, hx₀, -⟩ := (S.rep O).2 (baseLift O η Ψ hΨ)
    ⟨baseRepGL3_normalised_of_psi_eq_one η Ψ g₁ hM.Ψc, hN, x, GLift.ext hx, hIx⟩
  have hbase : IsBase η Ψ S.r.hom x₀ := congrArg GLift.hom hx₀
  have hSr : S.r.hom = push p B.r.hom := (congrArg GLift.hom hpr).symm
  have hnorm : Normalised cc g₁ S.r.hom := ((S.rep S.R).1 (AlgHom.id _ _)).1
  obtain ⟨R, _, _, _, WA, ε, qh, g, hw, hz, hkA, hq, hg, hkq, hpart⟩ :=
    mop_cover WB i W e f wf hrel p hp (nEq cc g₁ B.r.hom) nWt (mop_nEq_mem hent cc g₁) hpk
  have hwl : ∀ s, WA.wt (ε (.inl s)) = WB.wt s := fun s => (hw _).trans (hrel.1 s)
  have hl : ∀ s, ∃ h a b, WB.wt s = wt6 a - wt6 b ∧
      WB.z s = Ideal.Quotient.mk I (emb (U.r.hom h) a b - algebraMap O U.R (emb (r0 η Ψ (ι h)) a b)) ∧
      qh (WA.z (ε (.inl s))) = emb (S.r.hom (ι h)) a b - algebraMap O S.R (emb (r0 η Ψ (ι h)) a b) := fun s => by
    obtain ⟨h, a, b, h1, h2⟩ := hWB.1 s
    have h3 : WB.z s = Ideal.Quotient.mkₐ O I
        (emb (U.r.hom h) a b - algebraMap O U.R (emb (r0 η Ψ (ι h)) a b)) := by
      rw [h2, map_sub, AlgHom.commutes, emb_push]
      rfl
    refine ⟨h, a, b, h1, h3, ?_⟩
    have h4 : W.z (e (.inl s)) = i (WB.z s) := by
      rw [WPres.z, WPres.z, ← hrel.2.1, MvPowerSeries.rename_X]
    rw [hz, h4, h3, ← AlgHom.comp_apply i, map_sub, AlgHom.commutes, ← emb_push, hi, map_sub, AlgHom.commutes,
      hSr, emb_push]
    rfl
  have hco : ∀ s, ∃ γ a b, WA.wt s = wt6 a - wt6 b ∧
      qh (WA.z s) = emb (S.r.hom γ) a b - algebraMap O S.R (emb (r0 η Ψ γ) a b) := fun s => by
    obtain ⟨s | t, rfl⟩ := ε.surjective s
    · obtain ⟨h, a, b, h1, -, h3⟩ := hl s
      exact ⟨ι h, a, b, (hwl s).trans h1, h3⟩
    · obtain ⟨γ, a, b, h1, h2⟩ := hcoord t
      refine ⟨γ, a, b, (hw _).trans h1, ?_⟩
      rw [hz, h2, map_sub, AlgHom.commutes, hSr, emb_push]
  have hz0 : ∀ s, x₀ (qh (WA.z s)) = 0 := fun s => by
    obtain ⟨γ, a, b, -, h2⟩ := hco s
    rw [h2]
    exact base_coord hbase γ a b
  obtain ⟨h, hor⟩ := origin_of WA (x₀.comp qh) hz0
  have hbd : ∀ s, -2 ≤ WA.wt s ∧ WA.wt s ≤ 2 := fun s => by
    obtain ⟨γ, a, b, h1, -⟩ := hco s
    rw [h1]
    exact blockWeight_sub_mem_Icc a b
  set a : ℤ → ℕ := fun j => Nat.card {t // W.wt (e (.inr t)) = j} with ha
  have ha0 : ∀ j, ¬ (-2 ≤ j ∧ j ≤ 2) → a j = 0 := fun j hj => by
    haveI : IsEmpty {t // W.wt (e (.inr t)) = j} := ⟨fun t => hj (by rw [← t.2, ← hw]; exact hbd _)⟩
    exact Nat.card_of_isEmpty
  have hcnt : ∀ j, Nat.card {u // wf u = j} = a j + boxDef j := hcount
  have hgb : ∀ k, -2 ≤ Sum.elim wf nWt k ∧ Sum.elim wf nWt k ≤ 2 := by
    rintro (k | k)
    · by_contra hj
      have h1 := hcnt (wf k)
      have h2 : boxDef (wf k) = 0 := if_neg fun h3 => hj (by
        have := abs_le.1 h3
        exact ⟨by show -2 ≤ wf k; omega, by show wf k ≤ 2; omega⟩)
      rw [ha0 (wf k) hj, h2] at h1
      haveI : Nonempty {u // wf u = wf k} := ⟨⟨k, rfl⟩⟩
      exact Nat.card_pos.ne' h1
    · revert k
      show ∀ k, -2 ≤ nWt k ∧ nWt k ≤ 2
      decide
  have hgq : ∀ k, qh (g k) = 0 := fun k =>
    (hkq ▸ Ideal.subset_span ⟨k, rfl⟩ : (g k : R) ∈ RingHom.ker qh)
  obtain ⟨n1, n2, n3, n4, n5⟩ := mop_nWt
  obtain ⟨Q, hQ⟩ := UpperTheory.exists_eqns_of_weighted_generators WA.gr (WA.originA h) (a (-1) + 2) (a (-2) + 1) (a 1 + 3) (a 2 + 1) (a 0 + 3) g
    (Sum.elim wf nWt) hg (fun k => by
      show WA.origin h (g k) = 0
      rw [hor, AlgHom.comp_apply, hgq, map_zero]) hgb
    (by rw [mop_card, hcnt, n1]; rfl) (by rw [mop_card, hcnt, n2]; rfl) (by rw [mop_card, hcnt, n3]; rfl)
    (by rw [mop_card, hcnt, n4]; rfl) (by rw [mop_card, hcnt, n5]; rfl)
  obtain ⟨h', ψ, hψ, -⟩ := chart_add O ℤ _ WB hB τ₀ w φb hφb R WA τ ε hwl hkA
  refine ⟨{
    A := WA.A
    𝒜 := WA.gr
    x := WA.originA h
    wring := isWRing O R WA h hbd
    r := a (-1) + 2
    s := a (-2) + 1
    r' := a 1 + 3
    s' := a 2 + 1
    m := a 0 + 3
    Q := Q
    one_le := by omega
    smooth := ⟨τ₀ ⊕ τ, inferInstance, _, _, chart_gr O ℤ R WA h _ _ ψ hψ, fun j => ?_⟩
    q := qh.comp WA.A.val
    ker_q := ?_
    x₀ := x₀
    base := hbase
    x₀_q := by rw [← AlgHom.comp_assoc, ← hor]; rfl
    ent := fun γ a b => ?_
    dense := fun j y hy n => ?_
    pts := ?_
    der := ?_
    lift := ?_ }⟩
  · simp only [hw]
    rw [mop_card, hdim]
    show locDims j + a j = _
    have := ha0 j
    unfold locDims mDims
    split_ifs <;> first | omega | (subst_vars; omega)
  · rw [hQ]
    ext y
    rw [← (homog_span O R ℤ WA _ g _ hg).2 y, ← hkq]
    rfl
  · obtain ⟨y, hy, hy'⟩ := hpart _ _ (mop_mat_mem hent γ a b)
    refine ⟨⟨y, WA.part_le_A hy⟩, hy, ?_⟩
    rw [hSr]
    exact hy'
  · obtain ⟨F, hF, hFy⟩ := hy
    have h1 : (qh.comp WA.A.val) y = (qh.comp WA.π) F := congrArg qh hFy.symm
    rw [h1]
    exact UpperTheory.exists_span_entMon_approx_of_mem_wtPart η Ψ S.r.hom cc ((S.r.hasMult cc).trans hM.ηc) hnorm.atc WA.wt (qh.comp WA.π) _
      (fun s => mem_max_of_zero x₀ (hz0 s)) hco j F hF n
  · rw [hQ]
    exact hpts WA h qh hq g _ hg hkq
  · rw [hQ]
    exact hder WA h qh hq g _ hg hkq
  · intro a₀ _ D hD hDw xl hxl D₁ hD₁ hD₁I hD₁w hcomp
    have hxx : xl = x := ((U.rep O).2 (U.r.map x) trivial).unique (GLift.ext (hxl.trans hx.symm)) rfl
    subst hxx
    let Db : (U.R ⧸ I) →ₗ[O] O := (Submodule.liftQ (I.restrictScalars O) D₁ hD₁I) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv O I).symm.toLinearMap
    have hDb : ∀ y, Db (Ideal.Quotient.mk I y) = D₁ y := fun _ => rfl
    have hxo : ∀ y, WB.origin hB (Ideal.Quotient.mk I y) = xl y := fun y => DFunLike.congr_fun hBx y
    refine UpperTheory.exists_base_pointDerivation_of_weight_homogeneous WB hB WA h ε hwl hkA qh x₀ hor.symm (Ideal.Quotient.mkₐ O _).toLinearMap
      (Ideal.Quotient.mkₐ_surjective O _) (-1) D hD (fun s hs => ?_) Db (fun y y' => ?_) (fun s hs => ?_) fun s => ?_
    · obtain ⟨γ, a, b, h1, h2⟩ := hco s
      obtain ⟨u, a', b', h3, h4⟩ := mop_der_coord (η γ) (Ψ γ) a b
      rw [h2, h4 x₀ D hD _ (DFunLike.congr_fun hbase γ), hDw γ a' b' (by rwa [h3, ← h1]), smul_zero]
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y'
      rw [← map_mul, hDb, hDb, hDb, hxo, hxo]
      exact hD₁ y y'
    · obtain ⟨γ, a, b, h1, h2, -⟩ := hl s
      obtain ⟨u, a', b', h3, h4⟩ := mop_der_coord (η (ι γ)) (Ψ (ι γ)) a b
      rw [h2, hDb, h4 xl D₁ hD₁ _ (DFunLike.congr_fun hxl γ), hD₁w γ a' b' (by rwa [h3, ← h1]), smul_zero]
    · obtain ⟨γ, a, b, -, h2, h5⟩ := hl s
      obtain ⟨u, a', b', -, h4⟩ := mop_der_coord (η (ι γ)) (Ψ (ι γ)) a b
      rw [h2, h5, hDb, h4 xl D₁ hD₁ _ (DFunLike.congr_fun hxl γ), h4 x₀ D hD _ (DFunLike.congr_fun hbase (ι γ)),
        map_smul, ← hcomp]
      rfl
end

set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
namespace UpperTheory.V.U3
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (c.O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition c.O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (B : Univ (BoxCond N ι hι U I)) (WB : WPres c.O ℤ (U.R ⧸ I)),
      l ≠ 2 → Marks η Ψ cc g₁ → LocGood U I → CharCont Ψ → (∀ g ∈ N, r0 η Ψ g = 1) →
      IsLocPres U I WB → BoxPres B WB → Nonempty (Model S (PadicAlgCl l)) := by
  intro l _ c Γ H _ _ _ _ _ _ η Ψ N ι hι U I cc g₁ S B WB _ hM hL hΨ hN hWB hbox
  haveI := (UpperTheory.V.abelian₂.dvr_finite l c.O).1
  haveI : IsNoetherianRing c.O := PrincipalIdealRing.isNoetherianRing
  exact mop_main (@UpperTheory.exists_torus_twist_eq_localPoint_of_weightedPres l _ c) (@UpperTheory.exists_dualNumber_point_of_pointDerivation_vanishing l _ c) S B WB hM hL hΨ hN hWB hbox
end UpperTheory.V.U3
