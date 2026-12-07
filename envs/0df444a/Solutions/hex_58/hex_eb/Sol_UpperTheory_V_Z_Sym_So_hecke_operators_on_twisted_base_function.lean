-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.So.hecke_operators_on_twisted_base_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:45.034499+00:00
-- url     : https://prove2.me/submissions/33723543-d9f1-4d6b-94de-d0168a43d426

import Definitions.hex_08.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_UnitaryThreeTestFunctionHeckeRelations
import Definitions.hex_54.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_RpExistsUnique
import Definitions.hex_c8.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_RestrictedProductBoxFibre
import Definitions.hex_81.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OutInvMulMem
import Definitions.hex_61.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OutOrbit
import Definitions.hex_ab.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_LocalLevelOutsideSigma
import Definitions.hex_ac.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_FinsumShift
import Definitions.hex_eb.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ThFacts
import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_EUInvApply
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FinFacts
import Definitions.hex_5f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_UnitaryThreeTestFunctionHeckeRelations
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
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
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_a9.hex_be.Thm_UpperTheory_V_Hi_GlAx_Bd_mono
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_6c.hex_3f.Thm_UpperTheory_V_Z_Sym_Sig_eU_facts
import Theorems.hex_1f.hex_6a.Thm_UpperTheory_V_Z_Sym_Sig_finFacts
import Theorems.hex_6e.hex_59.Thm_UpperTheory_V_Z_Sym_Sig_thFacts
import Theorems.hex_7f.hex_09.Thm_UpperTheory_V_Z_Sym_So_datOk
import Theorems.hex_16.hex_1d.Thm_UpperTheory_V_Z_Sym_So_dcMap
import Theorems.hex_d9.hex_ae.Thm_UpperTheory_V_Z_Sym_So_opDc
import Theorems.hex_8b.hex_cb.Thm_UpperTheory_V_Z_Sym_So_uFBox
import Theorems.hex_0d.hex_65.Thm_UpperTheory_V_Z_Sym_Tf_rMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So
section Abs
private theorem one_congr {p q : Prop} (h : p ↔ q) : one p = one q := by rw [propext h]
private theorem one_pos {p : Prop} (h : p) : one p = 1 := if_pos h
private theorem one_neg {p : Prop} (h : ¬ p) : one p = 0 := if_neg h
variable {G : Type} [Group G]
private theorem dc_left {U : Subgroup G} {a u y : G} (hu : u ∈ U) : u * y ∈ DC U a ↔ y ∈ DC U a := by
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨u⁻¹ * p, U.mul_mem (U.inv_mem hu) hp, q, hq, ?_⟩
    have : y = u⁻¹ * (u * y) := by group
    rw [this, h]; simp only [mul_assoc]
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨u * p, U.mul_mem hu hp, q, hq, by simp only [mul_assoc]⟩
private theorem dc_right {U : Subgroup G} {a u y : G} (hu : u ∈ U) : y * u ∈ DC U a ↔ y ∈ DC U a := by
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨p, hp, q * u⁻¹, U.mul_mem hq (U.inv_mem hu), ?_⟩
    have : y = y * u * u⁻¹ := by group
    rw [this, h]; simp only [mul_assoc]
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q * u, U.mul_mem hq hu, by simp only [mul_assoc]⟩
private theorem dc_one {U : Subgroup G} {y : G} : y ∈ DC U (1 : G) ↔ y ∈ U := by
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    simpa using U.mul_mem hp hq
  · intro h
    exact ⟨y, h, 1, U.one_mem, by simp⟩
private theorem dc_sig {U : Subgroup G} (σ : G →* G) (h : ∀ u ∈ U, σ u ∈ U) (hi : ∀ g, σ (σ g) = g) (a y : G) :
    σ y ∈ DC U (σ a) ↔ y ∈ DC U a := by
  constructor
  · rintro ⟨p, hp, q, hq, e⟩
    refine ⟨σ p, h p hp, σ q, h q hq, ?_⟩
    have := congrArg σ e
    simpa [hi] using this
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨σ p, h p hp, σ q, h q hq, by simp⟩
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {B : Base Γ G V}
private theorem sgm_apply (s : B.Tw) (w g : G) : sgm s w g = w * s.θ g * w⁻¹ := rfl
variable {s : B.Tw} {w : G}
private theorem sgm_sgm (h : TwOk s w) (g : G) : sgm s w (sgm s w g) = g := by
  simp only [sgm_apply, map_mul, map_inv, h.inv, h.ww]; group
private theorem sgm_key (h : TwOk s w) (y : G) : sgm s w (s.θ y * w⁻¹) = w * y := by
  simp only [sgm_apply, map_mul, map_inv, h.inv, h.ww]; group
private theorem twisted_sigma_identity (h : TwOk s w) (y : G) : sgm s w (w * s.θ y) = y * w⁻¹ := by
  simp only [sgm_apply, map_mul, map_inv, h.inv, h.ww]; group
private theorem sgm_mem (h : TwOk s w) {u : G} (hu : u ∈ B.U) : sgm s w u ∈ B.U := h.pres u hu
private theorem isTest (h : TwOk s w) (a : G) (hf : AlgebraTools.FinOrb B.U B.U (sgm s w a)) : s.IsTest (fw B.U w a) := by
  have hom : ∀ u : B.U, (((B.ω u)⁻¹ : ℂˣ) : ℂ) = 1 := fun u => by rw [h.om]; simp
  refine ⟨fun u y => ?_, fun u y => ?_, ?_⟩
  · rw [hom, one_mul]
    refine one_congr ?_
    rw [mul_assoc]
    exact dc_left u.2
  · rw [hom, one_mul]
    refine one_congr ?_
    have e : y * s.θ u * w⁻¹ = y * w⁻¹ * (w * s.θ u * w⁻¹) := by group
    rw [e]
    exact dc_right (h.pres u u.2)
  · refine (hf.image fun q => w⁻¹ • q).subset ?_
    intro x hx
    have hx' : s.θ x.out * w⁻¹ ∈ DC B.U a := by
      by_contra hn
      exact hx (one_neg hn)
    have h2 := (dc_sig (sgm s w) (fun u hu => sgm_mem h hu) (sgm_sgm h) a _).2 hx'
    rw [sgm_key h] at h2
    obtain ⟨p, hp, q, hq, e⟩ := h2
    have e' : x.out = w⁻¹ * (p * sgm s w a * q) := eq_inv_mul_of_mul_eq e
    refine ⟨_, ⟨⟨p, hp⟩, rfl⟩, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    show ((w⁻¹ * (p * sgm s w a) : G) : G ⧸ B.U) = ((x.out : G) : G ⧸ B.U)
    rw [e']
    refine QuotientGroup.eq.2 ?_
    simpa [mul_assoc] using hq
private theorem conv_left (a : G) :
    (Base.Tw.one B).conv (fun y => one (y ∈ DC B.U a)) (fw B.U w 1) = fw B.U w a := by
  funext y
  show ∑ᶠ x : G ⧸ B.U, one (x.out ∈ DC B.U a) * fw B.U w 1 (x.out⁻¹ * y) = fw B.U w a y
  have hz : ∀ x : G ⧸ B.U, x ≠ ((y * w⁻¹ : G) : G ⧸ B.U) →
      one (x.out ∈ DC B.U a) * fw B.U w 1 (x.out⁻¹ * y) = 0 := by
    intro x hx
    have : ¬ (x.out⁻¹ * y * w⁻¹ ∈ DC B.U (1 : G)) := by
      intro hm
      apply hx
      rw [← QuotientGroup.out_eq' x]
      refine QuotientGroup.eq.2 ?_
      have := dc_one.1 hm
      simpa [mul_assoc] using this
    rw [fw, one_neg this, mul_zero]
  rw [finsum_eq_single _ _ hz]
  have hm : (((y * w⁻¹ : G) : G ⧸ B.U)).out⁻¹ * (y * w⁻¹) ∈ B.U :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have h1 : fw B.U w 1 ((((y * w⁻¹ : G) : G ⧸ B.U)).out⁻¹ * y) = 1 :=
    one_pos (dc_one.2 (by simpa [mul_assoc] using hm))
  rw [h1, mul_one]
  refine one_congr ?_
  have e : y * w⁻¹ = (((y * w⁻¹ : G) : G ⧸ B.U)).out * ((((y * w⁻¹ : G) : G ⧸ B.U)).out⁻¹ * (y * w⁻¹)) := by group
  conv_rhs => rw [e]
  exact (dc_right hm).symm
private theorem conv_right (h : TwOk s w) (a : G) :
    s.conv (fw B.U w 1) (fun y => one (y ∈ DC B.U a)) = fw B.U w (sgm s w a) := by
  funext y
  have hs : s.θ.symm y = s.θ y := (MulEquiv.symm_apply_eq _).2 (h.inv y).symm
  show ∑ᶠ x : G ⧸ B.U, fw B.U w 1 (s.θ x.out) * one (x.out⁻¹ * s.θ.symm y ∈ DC B.U a) = fw B.U w (sgm s w a) y
  rw [hs]
  have hiff : ∀ x : G, s.θ x * w⁻¹ ∈ DC B.U (1 : G) ↔ w * x ∈ B.U := by
    intro x
    rw [dc_one]
    constructor
    · intro hm
      have := sgm_mem h hm
      rwa [sgm_key h] at this
    · intro hm
      have := sgm_mem h hm
      rw [← sgm_key h, sgm_sgm h] at this
      exact this
  have hz : ∀ x : G ⧸ B.U, x ≠ ((w⁻¹ : G) : G ⧸ B.U) →
      fw B.U w 1 (s.θ x.out) * one (x.out⁻¹ * s.θ y ∈ DC B.U a) = 0 := by
    intro x hx
    have : ¬ (s.θ x.out * w⁻¹ ∈ DC B.U (1 : G)) := by
      intro hm
      apply hx
      rw [← QuotientGroup.out_eq' x]
      refine QuotientGroup.eq.2 ?_
      have := (hiff _).1 hm
      simpa [mul_assoc] using (B.U.inv_mem this)
    rw [fw, one_neg this, zero_mul]
  rw [finsum_eq_single _ _ hz]
  have hm : w * (((w⁻¹ : G) : G ⧸ B.U)).out ∈ B.U := by
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((w⁻¹ : G) : G ⧸ B.U))
    simpa [mul_assoc] using (B.U.inv_mem this)
  rw [fw, one_pos ((hiff _).2 hm), one_mul]
  refine one_congr ?_
  have e : (((w⁻¹ : G) : G ⧸ B.U)).out⁻¹ * s.θ y = (w * (((w⁻¹ : G) : G ⧸ B.U)).out)⁻¹ * (w * s.θ y) := by group
  rw [e, dc_left (B.U.inv_mem hm), ← twisted_sigma_identity h, dc_sig (sgm s w) (fun u hu => sgm_mem h hu) (sgm_sgm h)]
private theorem tw_one_mul (s : B.Tw) : (Base.Tw.one B).mul s = s := rfl
private theorem tw_mul_one (s : B.Tw) : s.mul (Base.Tw.one B) = s := rfl
private theorem ops (h : TwOk s w) (a : G) (hfa : AlgebraTools.FinOrb B.U B.U a) (hfs : AlgebraTools.FinOrb B.U B.U (sgm s w a))
    (hf1 : AlgebraTools.FinOrb B.U B.U (1 : G)) :
    s.IsTest (fw B.U w a) ∧
      s.R (fw B.U w a) = (Base.Tw.one B).R (fun y => one (y ∈ DC B.U a)) * s.R (fw B.U w 1) ∧
      s.R (fw B.U w (sgm s w a)) = s.R (fw B.U w 1) * (Base.Tw.one B).R (fun y => one (y ∈ DC B.U a)) := by
  have t1 : s.IsTest (fw B.U w 1) := isTest h 1 (by rwa [map_one])
  have ta := (opDc Γ G V B h.om a hfa).1
  refine ⟨isTest h a hfs, ?_, ?_⟩
  · have e := (Tf.rMul Γ G V B (Base.Tw.one B) s _ _ ta t1).2
    rw [tw_one_mul, conv_left] at e
    exact e.symm
  · have e := (Tf.rMul Γ G V B s (Base.Tw.one B) _ _ t1 ta).2
    rw [tw_mul_one, conv_right h] at e
    exact e.symm
end Abs
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
section Conc
private theorem fp_one {I : Type} (p : I → Prop) (h : ∀ᶠ v in Filter.cofinite, p v) :
    ∏ᶠ v, one (p v) = one (∀ v, p v) := by
  classical
  have hfin : {v | ¬ p v}.Finite := Filter.eventually_cofinite.1 h
  by_cases hall : ∀ v, p v
  · rw [one_pos hall]
    have : ∀ v, one (p v) = 1 := fun v => one_pos (hall v)
    simp only [this]
    exact finprod_one
  · rw [one_neg hall]
    obtain ⟨v, hv⟩ := not_forall.1 hall
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset) _ ?_]
    · exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hv) (one_neg hv)
    · intro x hx
      simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      intro hp
      exact hx (one_pos hp)
open Classical in
private theorem split_prod {I : Type} {f c : I → ℂ} (S T : Finset I) (hST : S ⊆ T) (hc : ∀ v ∉ T, c v = 1)
    (hf : ∀ v ∉ S, f v = c v) : ∏ᶠ v, f v = (∏ v ∈ S, f v) * ∏ v ∈ T \ S, c v := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) f ?_]
  · rw [← Finset.prod_sdiff hST, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun v hv => hf v (Finset.mem_sdiff.1 hv).2
  · intro v hv
    by_contra hn
    have hn' : v ∉ T := by simpa using hn
    exact hv (by rw [hf v (fun h => hn' (hST h)), hc v hn'])
private theorem theta_theta {K : Type} [Field K] {Δ : K} (g : U3 Δ) : theta Δ (theta Δ g) = g :=
  Subtype.ext (Matrix.ext fun _ _ => star_star _)
private theorem theta_KU {K O : Type} [Field K] [CommRing O] [Algebra O K] {Δ : K} {g : U3 Δ} (h : g ∈ KU O Δ) :
    theta Δ g ∈ KU O Δ := fun i j =>
  ⟨(h i j).2, by
    show IsInt O (star (star ((g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j)))
    rw [star_star]
    exact (h i j).1⟩
variable {F : Type} [Field F] [NumberField F] {Δ : F} (A : SD Δ)
private theorem jv_pos {v : Pl F} (h : v ∈ A.Sg) : A.dat.Jv v = ((A.V v).J 3).comap (eU (A.hs v h)) := by
  have e : A.dat.S v = (A.V v).data (A.hs v h) (A.Ry v) (A.χ v) := dif_pos h
  unfold Dat.Jv
  rw [if_pos (show v ∈ A.dat.Sg from h), e]
  rfl
private theorem jv_neg {v : Pl F} (h : v ∉ A.Sg) : A.dat.Jv v = KU (Ov v) _ := if_neg h
private theorem locOk (hok : A.Ok) : LocOk A := by
  have key : ∀ v (h : v ∈ A.Sg), _ := fun v (h : v ∈ A.Sg) =>
    let q := (datOk F Δ A hok).2.2.1 v h
    eU_facts (Kv v) (Ov v) q.1 q.2.1 (cv v Δ) (A.s v) (A.hs v h) q.2.2.1
  exact ⟨fun v h => (key v h).1, fun v h => (key v h).2.1⟩
variable {A}
private theorem dc_loc (L : LocOk A) {v : Pl F} (h : v ∈ A.Sg) (x a : U3 (cv v Δ)) {e : Fin 3 → (Kv v)ˣ}
    (ha : eU (A.hs v h) a = dg e) : x ∈ DC (A.dat.Jv v) a ↔ eU (A.hs v h) x ∈ (A.V v).DC e := by
  rw [jv_pos A h]
  have := (dcMap _ _ ℂ (eU (A.hs v h)) (L.bij v h) ((A.V v).J 3) a a).1 x
  rw [ha] at this
  exact this
private theorem exW (L : LocOk A) : ∃ w : GA Δ, (∀ v (h : v ∈ A.Sg), eU (A.hs v h) (w.1 v) = Phi (Kv v)) ∧
    ∀ v ∉ A.Sg, w.1 v = 1 := by
  classical
  choose f hf using fun v (h : v ∈ A.Sg) => (L.bij v h).2 (Phi (Kv v))
  have hm : (fun v => if h : v ∈ A.Sg then f v h else 1) ∈ RP (fun v : Pl F => U3 (cv v Δ)) fun v => KU (Ov v) (cv v Δ) := by
    show ∀ᶠ v in Filter.cofinite, (if h : v ∈ A.Sg then f v h else 1) ∈ KU (Ov v) (cv v Δ)
    refine ((Finset.finite_toSet A.Sg).eventually_cofinite_notMem).mono fun v h => ?_
    have h' : v ∉ A.Sg := h
    rw [dif_neg h']
    exact one_mem _
  refine ⟨⟨_, hm⟩, fun v h => ?_, fun v h => ?_⟩
  · show eU (A.hs v h) (if h : v ∈ A.Sg then f v h else 1) = _
    rw [dif_pos h, hf]
  · show (if h : v ∈ A.Sg then f v h else 1) = 1
    rw [dif_neg h]
open Classical in
private theorem orbital_function_eq_weighted (L : LocOk A) {a w : GA Δ} {d : ParN F 3}
    (hw : ∀ v (h : v ∈ A.Sg), eU (A.hs v h) (w.1 v) = Phi (Kv v)) (hw' : ∀ v ∉ A.Sg, w.1 v = 1)
    (ha : A.IsElG a d) (y : GA Δ) : A.F0 d y = fw A.dat.UG w a y := by
  have hbox := (uFBox (Pl F) (GA Δ) _ _ A.dat.Jv (rpg _ _) A.Sg (fun v h => jv_neg A h) a (fun v h => by
    show a.1 v ∈ _
    rw [ha.2 v h]
    exact one_mem _)).1 (y * w⁻¹)
  let P : Pl F → Prop := fun v => (v ∈ A.Sg → (y * w⁻¹).1 v ∈ DC (A.dat.Jv v) (a.1 v)) ∧
    (v ∉ A.Sg → (y * w⁻¹).1 v ∈ A.dat.Jv v)
  have hfac : ∀ v, (if h : v ∈ A.Sg then (A.V v).unitaryDoubleCosetIndicator (d v) (eU (A.hs v h) (y.1 v)) else one (y.1 v ∈ KU (Ov v) _)) =
      one (P v) := by
    intro v
    by_cases h : v ∈ A.Sg
    · rw [dif_pos h]
      show one _ = _
      refine one_congr ?_
      have e1 : eU (A.hs v h) ((y * w⁻¹).1 v) = eU (A.hs v h) (y.1 v) * (Phi (Kv v))⁻¹ := by
        show eU _ (y.1 v * (w.1 v)⁻¹) = _
        rw [map_mul, map_inv, hw v h]
      rw [← e1, ← dc_loc L h _ _ (ha.1 v h)]
      exact ⟨fun q => ⟨fun _ => q, fun hn => absurd h hn⟩, fun q => q.1 h⟩
    · rw [dif_neg h]
      refine one_congr ?_
      have e1 : (y * w⁻¹).1 v = y.1 v := by
        show y.1 v * (w.1 v)⁻¹ = _
        rw [hw' v h]
        simp
      constructor
      · intro q
        exact ⟨fun h' => absurd h' h, fun _ => by rw [e1, jv_neg A h]; exact q⟩
      · intro q
        have := q.2 h
        rwa [e1, jv_neg A h] at this
  have hae : ∀ᶠ v in Filter.cofinite, P v := by
    have h0 : ∀ᶠ v in Filter.cofinite, (y * w⁻¹).1 v ∈ KU (Ov v) (cv v Δ) := (y * w⁻¹).2
    filter_upwards [h0, (Finset.finite_toSet A.Sg).eventually_cofinite_notMem] with v h1 h2
    have h2' : v ∉ A.Sg := h2
    exact ⟨fun h => absurd h h2', fun _ => by rw [jv_neg A h2']; exact h1⟩
  unfold SD.F0 fw
  rw [finprod_congr hfac, fp_one P hae]
  refine one_congr ?_
  refine Iff.trans ?_ hbox.symm
  exact ⟨fun q => ⟨fun v h => (q v).1 h, fun v h => (q v).2 h⟩, fun q v => ⟨q.1 v, q.2 v⟩⟩
private theorem el_fin (L : LocOk A) {a : GA Δ} {d : ParN F 3} (ha : A.IsElG a d) :
    AlgebraTools.FinOrb A.dat.UG A.dat.UG a := by
  refine (uFBox (Pl F) (GA Δ) _ _ A.dat.Jv (rpg _ _) A.Sg (fun v h => jv_neg A h) a (fun v h => by
    show a.1 v ∈ _
    rw [ha.2 v h]
    exact one_mem _)).2.1 fun v h => ?_
  rw [jv_pos A h]
  exact ((dcMap _ _ ℂ (eU (A.hs v h)) (L.bij v h) ((A.V v).J 3) (a.1 v) (a.1 v)).2.1).2
    (((finFacts (Kv v) (A.V v)).2.2.2.2.2 3).1 _)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ch : F → ℂ} {B : Base (U3 Δ) (GA Δ) V} {s : B.Tw}
private theorem twOk (hok : A.Ok) (L : LocOk A) (hB : A.dat.IsBG ch B s) {w : GA Δ}
    (hw : ∀ v (h : v ∈ A.Sg), eU (A.hs v h) (w.1 v) = Phi (Kv v)) (hw' : ∀ v ∉ A.Sg, w.1 v = 1) : TwOk s w := by
  refine ⟨hB.ω, fun g => ?_, ?_, fun u hu => ?_⟩
  · refine Subtype.ext (funext fun v => ?_)
    rw [hB.θ, hB.θ, theta_theta]
  · refine Subtype.ext (funext fun v => ?_)
    rw [hB.θ]
    show _ = (w.1 v)⁻¹
    by_cases h : v ∈ A.Sg
    · apply (L.bij v h).1
      rw [L.th v h, map_inv, hw v h, (thFacts (Kv v) (A.V v)).2.2.2.2.1]
    · rw [hw' v h]
      simp
  · rw [hB.U] at hu ⊢
    have mem := (datOk F Δ A hok).2.2.2.1
    rw [mem] at hu ⊢
    refine ⟨fun v h => ?_, fun v h => ?_⟩
    · have := (thFacts (Kv v) (A.V v)).2.1 _ (hu.1 v h)
      show eU _ (w.1 v * (s.θ u).1 v * (w.1 v)⁻¹) ∈ _
      rw [hB.θ, map_mul, map_mul, map_inv, hw v h, L.th v h]
      exact this
    · show w.1 v * (s.θ u).1 v * (w.1 v)⁻¹ ∈ _
      rw [hB.θ, hw' v h]
      simpa using theta_KU (hu.2 v h)
private theorem el_sg (L : LocOk A) (hB : A.dat.IsBG ch B s) {w : GA Δ}
    (hw : ∀ v (h : v ∈ A.Sg), eU (A.hs v h) (w.1 v) = Phi (Kv v)) (hw' : ∀ v ∉ A.Sg, w.1 v = 1)
    {a : GA Δ} {d : ParN F 3} (ha : A.IsElG a d) : A.IsElG (sgm s w a) (SD.sg d) := by
  refine ⟨fun v h => ?_, fun v h => ?_⟩
  · show eU _ (w.1 v * (s.θ a).1 v * (w.1 v)⁻¹) = _
    rw [hB.θ, map_mul, map_mul, map_inv, hw v h, L.th v h, ha.1 v h]
    have e : d v = ![d v 0, d v 1, d v 2] := funext fun i => by fin_cases i <;> rfl
    have := (thFacts (Kv v) (A.V v)).2.2.1 (d v 0) (d v 1) (d v 2)
    rw [← e] at this
    exact this
  · show w.1 v * (s.θ a).1 v * (w.1 v)⁻¹ = 1
    rw [hB.θ, hw' v h, ha.2 v h]
    simp
private theorem el_one : A.IsElG (1 : GA Δ) (1 : ParN F 3) := by
  refine ⟨fun v h => ?_, fun v h => rfl⟩
  show eU (A.hs v h) 1 = diagT _ _ 1
  rw [map_one, map_one]
open Classical in
private theorem FG_eq (t : Dat.Par F) (g : GA Δ) : A.dat.FG t g = ∑ y ∈ A.Ys, A.F0 (A.dG t y) g := by
  have hfin : {v | g.1 v ∉ KU (Ov v) (cv v Δ)}.Finite := Filter.eventually_cofinite.1 g.2
  let T : Finset (Pl F) := A.Sg ∪ hfin.toFinset
  let c : Pl F → ℂ := fun v => one (g.1 v ∈ KU (Ov v) (cv v Δ))
  have hc : ∀ v ∉ T, c v = 1 := fun v hv => one_pos (by
    by_contra hn
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hn)))
  have hST : A.Sg ⊆ T := Finset.subset_union_left
  have e1 : A.dat.FG t g = (∏ v ∈ A.Sg, A.dat.fGv t v (g.1 v)) * ∏ v ∈ T \ A.Sg, c v := by
    exact split_prod (f := fun v => A.dat.fGv t v (g.1 v)) (c := c) _ _ hST hc fun v h => if_neg h
  have e2 : ∀ y, A.F0 (A.dG t y) g = (∏ v ∈ A.Sg, if h : v ∈ A.Sg then (A.V v).unitaryDoubleCosetIndicator (A.dG t y v) (eU (A.hs v h) (g.1 v))
      else one (g.1 v ∈ KU (Ov v) _)) * ∏ v ∈ T \ A.Sg, c v := fun y => by
    exact split_prod (f := fun v => if h : v ∈ A.Sg then (A.V v).unitaryDoubleCosetIndicator (A.dG t y v) (eU (A.hs v h) (g.1 v))
      else one (g.1 v ∈ KU (Ov v) _)) (c := c) _ _ hST hc fun v h => dif_neg h
  let b : ∀ v : A.Sg, (Kv v.1)ˣ → ℂ := fun v r =>
    (A.V v.1).unitaryDoubleCosetIndicator ![t v.1 * (unif (Kv v.1))⁻¹, r, (unif (Kv v.1))⁻¹] (eU (A.hs v.1 v.2) (g.1 v.1))
  have l1 : ∏ v ∈ A.Sg, A.dat.fGv t v (g.1 v) = ∏ v : A.Sg, ∑ r ∈ A.Ry v.1, b v r := by
    rw [← Finset.prod_coe_sort A.Sg]
    refine Finset.prod_congr rfl fun v _ => ?_
    have e : A.dat.S v.1 = (A.V v.1).data (A.hs v.1 v.2) (A.Ry v.1) (A.χ v.1) := dif_pos v.2
    unfold Dat.fGv
    rw [if_pos (show v.1 ∈ A.dat.Sg from v.2), e]
    rfl
  have l2 : ∀ y, (∏ v ∈ A.Sg, if h : v ∈ A.Sg then (A.V v).unitaryDoubleCosetIndicator (A.dG t y v) (eU (A.hs v h) (g.1 v))
      else one (g.1 v ∈ KU (Ov v) _)) = ∏ v : A.Sg, b v (y v) := fun y => by
    rw [← Finset.prod_coe_sort A.Sg]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [dif_pos v.2]
    have e : A.dG t y v.1 = ![t v.1 * (unif (Kv v.1))⁻¹, y v, (unif (Kv v.1))⁻¹] := by
      unfold SD.dG
      rw [dif_pos v.2]
    rw [e]
  rw [e1, l1]
  simp only [e2, l2]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.prod_univ_sum]
  rfl
end Conc
end UpperTheory.V.Z.Sym.So
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So
theorem _root_.solution :
    UpperTheory.V.Z.Sym.So.UnitaryThreeTestFunctionHeckeRelations := by
  intro F _ _ Δ A hok V _ _ ch B s hB
  have L := locOk A hok
  obtain ⟨w, hw, hw'⟩ := exW L
  have T := twOk hok L hB hw hw'
  have hU := hB.U
  have hfin : ∀ a d, A.IsElG a d → AlgebraTools.FinOrb B.U B.U a := fun a d ha => hU ▸ el_fin L ha
  have hF : ∀ a d, A.IsElG a d → A.F0 d = fw B.U w a := fun a d ha => funext fun y => by
    rw [hU]
    exact orbital_function_eq_weighted L hw hw' ha y
  refine ⟨fun d g hg => ?_, fun t _ => funext fun g => FG_eq t g⟩
  have hs := el_sg L hB hw hw' hg
  have h1 : A.IsElG (1 : GA Δ) (1 : ParN F 3) := el_one
  obtain ⟨o1, o2, o3⟩ := ops T g (hfin _ _ hg) (hfin _ _ hs) (hfin _ _ h1)
  rw [hF _ _ hg, hF _ _ hs, hF _ _ h1]
  exact ⟨o1, o2, o3⟩
end UpperTheory.V.Z.Sym.So
