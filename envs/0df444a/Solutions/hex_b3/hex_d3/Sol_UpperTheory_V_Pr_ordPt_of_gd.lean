-- Prove2me | solution 1 for UpperTheory.V.Pr.ordPt_of_gd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:05.127719+00:00
-- url     : https://prove2.me/submissions/e65ed112-574e-44f4-af69-b3740a2fbd6f

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_cd.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ValuationRingClearLastRowEntry
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Definitions.hex_5a.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_TriangularOfReducibleRankThree
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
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
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_2c.hex_51.Thm_UpperTheory_Reformulated_B_Qf19_exists_canon
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d5.hex_4c.Thm_UpperTheory_V_B5_InPow_mul
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_d7.hex_ce.Thm_UpperTheory_V_Loc_lemma2c
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult
import Theorems.hex_c9.hex_fb.Thm_UpperTheory_V_U3_dat_facts
import Theorems.hex_b9.hex_0d.Thm_UpperTheory_V_U3_dat_loc
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_8c.hex_db.Thm_UpperTheory_V_UnitaryThreeInertia_exists_canon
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
private theorem go_up {K : Type} [Field K] (T m : Matrix (Fin 3) (Fin 3) K) (d : Fin 3 → K)
    (hT : T.BlockTriangular id) (hd : ∀ a b, a ≠ b → T b b ≠ d a) (e : T * m = m * Matrix.diagonal d) :
    m.BlockTriangular id := by
  have t10 : T 1 0 = 0 := hT (by decide)
  have t20 : T 2 0 = 0 := hT (by decide)
  have t21 : T 2 1 = 0 := hT (by decide)
  have e' : ∀ b a, T b 0 * m 0 a + T b 1 * m 1 a + T b 2 * m 2 a = m b a * d a := fun b a => by
    have := congrFun (congrFun e b) a
    rwa [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three] at this
  have h2 : ∀ a, a ≠ 2 → m 2 a = 0 := fun a ha => by
    have := e' 2 a
    rw [t20, t21] at this
    refine (mul_eq_zero.1 (?_ : (T 2 2 - d a) * m 2 a = 0)).resolve_left (sub_ne_zero.2 (hd a 2 ha))
    linear_combination this
  have h1 : m 1 0 = 0 := by
    have := e' 1 0
    rw [t10, h2 0 (by decide)] at this
    refine (mul_eq_zero.1 (?_ : (T 1 1 - d 0) * m 1 0 = 0)).resolve_left (sub_ne_zero.2 (hd 0 1 (by decide)))
    linear_combination this
  have h20 := h2 0 (by decide)
  have h21 := h2 1 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simpa
private theorem go_diag {C : Type} [CommRing C] {X Y : Matrix (Fin 3) (Fin 3) C} (hX : X.BlockTriangular id)
    (hY : Y.BlockTriangular id) (a : Fin 3) : (X * Y) a a = X a a * Y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hX h, zero_mul]
    · rw [hY h, mul_zero]
  · simp
private theorem go_conj {K : Type} [Field K] (m : GL (Fin 3) K) (hm : m.val.BlockTriangular id)
    (Y : Matrix (Fin 3) (Fin 3) K) (hY : Y.BlockTriangular id) :
    ((m⁻¹).val * Y * m.val).BlockTriangular id ∧ ∀ a, ((m⁻¹).val * Y * m.val) a a = Y a a := by
  have hi : (m⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    haveI := m.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hm
  refine ⟨(hi.mul hY).mul hm, fun a => ?_⟩
  rw [go_diag (hi.mul hY) hm, go_diag hi hY, mul_right_comm, ← go_diag hi hm, Units.inv_mul, Matrix.one_apply_eq,
    one_mul]
private theorem go_mat {D C : Type} [Group D] [CommRing C] (r : D →* GG 3 C) (h : GL (Fin 3) C) (g : D)
    (hg : (r g).right = 1) : (conjBy h⁻¹ r g).mat = (h⁻¹).val * (r g).mat * h.val := by
  simp [conjBy, GG.mat, hg]
private theorem diagonal_character_rep_matrix {O D : Type} [CommRing O] [Group D] (η : D →* ℤˣ) (Ψ : D →* Oˣ) (g : D) :
    (r0 η Ψ g).mat = Matrix.diagonal fun a => UnitaryThreeInertia.psi Ψ a g := rfl
private theorem go_unit {O D : Type} [CommRing O] [Group D] (Ψ : D →* Oˣ) (x : D)
    (hu : IsUnit ((Ψ x : O) ^ 2 - 1)) (a b : Fin 3) (hab : a ≠ b) : IsUnit (UnitaryThreeInertia.psi Ψ a x - UnitaryThreeInertia.psi Ψ b x) := by
  have e0 : UnitaryThreeInertia.psi Ψ 0 x = Ψ x := by simp [UnitaryThreeInertia.psi, wt1]
  have e1 : UnitaryThreeInertia.psi Ψ 1 x = 1 := by simp [UnitaryThreeInertia.psi, wt1]
  have e2 : UnitaryThreeInertia.psi Ψ 2 x = ((Ψ x)⁻¹ : Oˣ) := by simp [UnitaryThreeInertia.psi, wt1]
  generalize Ψ x = t at *
  have ht : (t : O) * (t⁻¹ : Oˣ) = 1 := Units.mul_inv t
  have h01 : IsUnit (UnitaryThreeInertia.psi Ψ 0 x - UnitaryThreeInertia.psi Ψ 1 x) := by
    rw [e0, e1]
    exact isUnit_of_mul_isUnit_left (y := (t : O) + 1) (by convert hu using 1; ring)
  have h02 : IsUnit (UnitaryThreeInertia.psi Ψ 0 x - UnitaryThreeInertia.psi Ψ 2 x) := by
    rw [e0, e2]
    exact isUnit_of_mul_isUnit_left (y := (t : O)) (by convert hu using 1; linear_combination -ht)
  have h12 : IsUnit (UnitaryThreeInertia.psi Ψ 1 x - UnitaryThreeInertia.psi Ψ 2 x) := by
    rw [e1, e2]
    exact isUnit_of_mul_isUnit_left (y := (t : O) * (t + 1))
      (by convert hu using 1; linear_combination (-(t : O) - 1) * ht)
  have hs : ∀ {u v : O}, IsUnit (u - v) → IsUnit (v - u) := fun h => by rw [← neg_sub]; exact h.neg
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption | exact hs (by assumption)
private theorem go_uadd {A : Type} [CommRing A] [IsLocalRing A] {u v : A} (hu : IsUnit u) (h : v - u ∈ maximalIdeal A) :
    IsUnit v := by
  by_contra hv
  have h1 : v ∈ maximalIdeal A := hv
  have h2 : u ∈ maximalIdeal A := by simpa using Ideal.sub_mem _ h1 h
  exact h2 hu
private theorem triangular_of_reducible_rank_three {O A K D : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [Algebra O A] [Field K] [Algebra O K] [Group D]
    (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (r : D →* GG 3 A) (hr : UnitaryThreeInertia.Red η Ψ r) (j : A →ₐ[O] K)
    (hj : Function.Injective j) (x : D) (hx : x ∈ I) (hη : η x = 1) (hu : IsUnit ((Ψ x : O) ^ 2 - 1))
    (k : GL (Fin 3) K) (hk : UnitaryThreeInertia.TriIn η Ψ I (push j r) k) : UnitaryThreeInertia.CondT η Ψ I r := by
  have hw : ∀ a b : Fin 3, wt a b < 0 ↔ b < a := by decide
  have hd : ∀ a, (r x).mat a a - algebraMap O A (UnitaryThreeInertia.psi Ψ a x) ∈ maximalIdeal A := fun a => by
    simpa [diagonal_character_rep_matrix] using hr.red x a a
  have ho : ∀ a b, a ≠ b → (r x).mat a b ∈ maximalIdeal A := fun a b hab => by
    simpa [diagonal_character_rep_matrix, hab] using hr.red x a b
  have hU := fun a b hab => (go_unit Ψ x hu a b hab).map (algebraMap O A)
  obtain ⟨h, h1, h2, h3⟩ := UnitaryThreeInertia.exists_canon (r x).mat (fun a b hab => go_uadd (hU a b hab) (by
    convert Ideal.sub_mem _ (hd a) (hd b) using 1
    rw [map_sub]; ring)) ho
  obtain ⟨d, hdd⟩ : ∃ d, Matrix.diagonal d = (h⁻¹).val * (r x).mat * h.val := ⟨_, h3.diagonal_diag⟩
  have hX : (r x).mat * h.val = h.val * Matrix.diagonal d := by
    rw [hdd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hdm : ∀ a, d a - (r x).mat a a ∈ maximalIdeal A := fun a => by
    have e := congrFun (congrFun hX a) a
    rw [Matrix.mul_diagonal, h2, one_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), h2,
      mul_one] at e
    rw [← e, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun b hb => Ideal.mul_mem_right _ _ (ho a b (Finset.ne_of_mem_erase hb).symm)
  let h' : GL (Fin 3) K := Matrix.GeneralLinearGroup.map (j : A →+* K) h
  have hm : ∀ g, η g = 1 → (push j r g).right = 1 := fun g hg => (hr.mult g).trans hg
  have hT : ∀ g, η g = 1 → ((k⁻¹).val * (push j r g).mat * k.val).BlockTriangular id := fun g hg a b hab => by
    rw [← go_mat _ _ _ (hm g hg)]
    exact hk.tri g hg a b ((hw a b).2 hab)
  have hI : ∀ g ∈ I, η g = 1 → ∀ a, ((k⁻¹).val * (push j r g).mat * k.val) a a = algebraMap O K (UnitaryThreeInertia.psi Ψ a g) :=
    fun g hg hg' a => by
      rw [← go_mat _ _ _ (hm g hg')]
      exact hk.ine g hg hg' a
  have hup : (k⁻¹ * h').val.BlockTriangular id := by
    refine go_up _ _ (fun a => j (d a)) (hT x hη) (fun a b hab => ?_) ?_
    · rw [hI x hx hη, ← j.commutes, ← sub_ne_zero, ← map_sub]
      refine ((go_uadd (hU b a hab.symm) ?_).map j).ne_zero
      convert (maximalIdeal A).neg_mem (Ideal.add_mem _ (hdm a) (hd a)) using 1
      rw [map_sub]; ring
    · have e := congrArg (fun M => M.map (j : A →+* K)) hX
      simp only [Matrix.map_mul, Matrix.diagonal_map (map_zero (j : A →+* K))] at e
      rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc k.val, Units.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc]
      exact congrArg _ e
  have key : ∀ g, η g = 1 → ∀ a b, j ((conjBy h⁻¹ r g).mat a b) =
      (((k⁻¹ * h')⁻¹).val * ((k⁻¹).val * (push j r g).mat * k.val) * (k⁻¹ * h').val) a b := fun g hg a b => by
    have e : ((k⁻¹ * h')⁻¹).val * ((k⁻¹).val * (push j r g).mat * k.val) * (k⁻¹ * h').val =
        (h'⁻¹).val * (push j r g).mat * h'.val := by
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [e, go_mat _ _ _ ((hr.mult g).trans hg), ← map_inv]
    show ((h⁻¹).val * (r g).mat * h.val).map (j : A →+* K) a b = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨h, h1, fun g hg a b hab => hj ?_, fun g hg hg' a => hj ?_⟩
  · rw [key g hg, map_zero]
    exact (go_conj _ hup _ (hT g hg)).1 ((hw a b).1 hab)
  · rw [key g hg', (go_conj _ hup _ (hT g hg')).2, hI g hg hg', j.commutes]
private theorem go_tr {O A H G : Type} [CommRing O] [CommRing A] [Algebra O A] [Group H] [Group G]
    (η : G →* ℤˣ) (Ψ : G →* Oˣ) (r : G →* GG 3 A) (ι : H →* G) (J : Subgroup H) (Dc In : Subgroup G)
    (hD : ι.range = Dc) (hI : J.map ι = In) (k : GL (Fin 3) A)
    (hk : UnitaryThreeInertia.TriIn (η.comp ι) (Ψ.comp ι) J (r.comp ι) k) :
    UnitaryThreeInertia.TriIn (η.comp Dc.subtype) (Ψ.comp Dc.subtype) (In.subgroupOf Dc) (r.comp Dc.subtype) k := by
  subst hD hI
  constructor
  · rintro ⟨_, σ, rfl⟩ hg
    exact hk.tri σ hg
  · rintro ⟨s, hs⟩ ⟨σ, hσ, e⟩ hg
    obtain rfl : ι σ = s := e
    exact hk.ine σ hσ hg
private theorem go_r0map {G A B : Type} [Group G] [CommRing A] [CommRing B] (φ : A →+* B) (η : G →* ℤˣ) (Ψ : G →* Aˣ)
    (g : G) (a b : Fin 3) :
    (r0 η ((Units.map φ.toMonoidHom).comp Ψ) g).mat a b = φ ((r0 η Ψ g).mat a b) := by
  simp only [GG.mat, unitaryThreeReflection_left, tor_val]
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact (congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) (Ψ g) (wt1 a))).symm
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
private theorem go_push {O R A Γ : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [Alg.IsCO O R]
    [CommRing A] [IsLocalRing A] [Algebra O A] [Group Γ] [TopologicalSpace Γ] {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ}
    (r : GLift O η Ψ R) (f : R →ₐ[O] A) (hf : IsLocalHom f) :
    UnitaryThreeInertia.Red η Ψ (push f r.hom) ∧ UnitaryThreeInertia.AdicCont (maximalIdeal A) (push f r.hom) := by
  have hm : ∀ y ∈ maximalIdeal R, f y ∈ maximalIdeal A := fun y hy hu => hy (hf.map_nonunit y hu)
  refine ⟨⟨fun g => r.hasMult g, fun g a b => ?_⟩, fun n => ?_⟩
  · show f ((r.hom g).mat a b) - algebraMap O A ((r0 η Ψ g).mat a b) ∈ _
    rw [← f.commutes, ← map_sub]
    refine hm _ ((Alg.res_eq_zero_iff O R _).1 ?_)
    have h2 : Alg.res O R ((r.hom g).mat a b) = (rbar O η Ψ g).mat a b :=
      congrArg (fun x : GG 3 (ResidueField O) => x.mat a b) (r.red g)
    have h3 : (rbar O η Ψ g).mat a b = residue O ((r0 η Ψ g).mat a b) := go_r0map _ _ _ _ _ _
    rw [map_sub, AlgHom.commutes, h2, h3]
    exact sub_self _
  · have hle : maximalIdeal R ^ n ≤ (maximalIdeal A ^ n).comap (f : R →+* A) :=
      le_trans (Ideal.pow_right_mono (fun y hy => hm y hy) n) (Ideal.le_comap_pow _ n)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    have h := fun p : Fin 3 × Fin 3 =>
      ((r.cont p.1 p.2 n).comp (Ideal.quotientMap _ (f : R →+* A) hle)).eventually_eq g
    filter_upwards [Filter.eventually_all.2 h] with g' hg'
    exact Matrix.ext fun a b => hg' (a, b)
end

set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
namespace UpperTheory.V.Pr
theorem _root_.solution :
    Loc.LocalPublishedTheorems → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (g₁ : G ℚ Ω), D.Marked g₁ → ∀ (U : D.ULoc) (S : D.Ring U g₁),
    ∀ (B : ValuationSubring Ω), (∀ x, x ∈ B ↔ ‖D.j x‖ ≤ 1) → ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra c.O A] (f : S.R →ₐ[c.O] A), IsLocalHom f →
      OrdPt l D.η D.Ψ D.cc g₁ B (U3.push f S.r.hom) := by
  intro hP Ω _ _ _ K _ _ _ l _ c N _ e ψ D g₁ _ U S B hB A _ _ _ _ _ f hf
  have hid : S.r.map (AlgHom.id c.O S.R) = S.r := GLift.ext rfl
  have h0 := (S.rep S.R).1 (AlgHom.id c.O S.R)
  rw [hid] at h0
  obtain ⟨hn, hk, φ, hφ, hI⟩ := h0
  obtain ⟨hred, hcont⟩ := go_push S.r f hf
  obtain ⟨B₀, hl, hD, hIn, -, hB₀, -⟩ := dat_loc D
  obtain rfl : B = B₀ := ValuationSubring.ext _ _ fun x => (hB x).trans (hB₀ x).symm
  refine ⟨hred, hcont, ⟨?_, ?_, ?_⟩, fun B' hB' s hs hη hΨ => ?_, ?_⟩
  · show (S.r.hom D.cc).mat.map (f : S.R →+* A) = 1
    rw [hn.atc, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := congrArg f hn.z12
    rw [map_zero, zmat, Matrix.sub_apply, map_sub] at this
    exact this
  · have := congrArg f hn.z21
    rw [map_zero, zmat, Matrix.sub_apply, map_sub] at this
    exact this
  · show GG.map (f : S.R →+* A) (S.r.hom s) = 1
    rw [hk s ⟨B', hB', hs, ?_⟩, map_one]
    refine SemidirectProduct.ext ?_ hη
    show tor _ (Units.map _ (D.Ψ s)) = 1
    rw [hΨ, map_one, map_one]
  · obtain ⟨hη, x, hx, hu⟩ := (dat_facts D).2.2.2.2.2.2.2.2.2.2 B hl
    let j₀ : A →ₐ[c.O] FractionRing A := IsScalarTower.toAlgHom c.O A (FractionRing A)
    have h1 : (U.r.map φ).hom = S.r.hom.comp D.ι := congrArg GLift.hom hφ
    obtain ⟨K', _, _, _, _, _, k, hk'⟩ := @Loc.lemma2c hP l _ c.O _ _ c.dvr _ _ c.fin
      (UpperTheory.V.Base.dvrFacts l c.O).2.2.2.1 D.loc U (FractionRing A) _ _
      ((push j₀ (push f S.r.hom)).comp D.ι) ⟨j₀.comp (f.comp φ), by
        refine MonoidHom.ext fun g => ?_
        show GG.map (j₀ : A →+* FractionRing A) (GG.map (f : S.R →+* A) ((U.r.map φ).hom g)) = _
        rw [h1]
        rfl, fun y hy => by
        have : φ y = 0 := hI hy
        show j₀ (f (φ y)) = 0
        rw [this, map_zero, map_zero]⟩
    let j : A →ₐ[c.O] K' := (IsScalarTower.toAlgHom c.O (FractionRing A) K').comp j₀
    have hj : Function.Injective j :=
      (algebraMap (FractionRing A) K').injective.comp (IsFractionRing.injective A (FractionRing A))
    exact triangular_of_reducible_rank_three _ _ _ _ ⟨fun g => hred.mult _, fun g => hred.red _⟩ j hj ⟨x, hx.1⟩ hx (hη hx) hu k
      (go_tr D.η D.Ψ (push j (push f S.r.hom)) D.ι (Loc.Iq l) _ _ hD hIn k hk')
end UpperTheory.V.Pr
