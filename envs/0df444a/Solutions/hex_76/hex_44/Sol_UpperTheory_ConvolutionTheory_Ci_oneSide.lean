-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Ci.oneSide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:52.773307+00:00
-- url     : https://prove2.me/submissions/05da37f2-e0ca-4683-9739-3f6249f427a6

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_dd.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
import Definitions.hex_44.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_OneSide
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_7b.hex_b3.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_coe_compr_apply
import Theorems.hex_cf.hex_e5.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lE
import Theorems.hex_5e.hex_59.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lEi
import Theorems.hex_82.hex_e3.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lF
import Theorems.hex_9e.hex_18.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lFi
import Theorems.hex_f1.hex_e0.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lH
import Theorems.hex_d3.hex_36.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lHi
import Theorems.hex_4b.hex_57.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK0
import Theorems.hex_41.hex_81.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK1
import Theorems.hex_2c.hex_02.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZ
import Theorems.hex_84.hex_2f.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZi
import Theorems.hex_57.hex_46.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_tC
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_eb.hex_91.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofIrreducible
import Theorems.hex_2f.hex_28.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofSummand
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_9d.hex_c4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isClosed_cuspidalL2
import Theorems.hex_9a.hex_50.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isInvariant_cuspidalL2
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
import Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_4d.hex_36.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_1a.hex_a9.Thm_UpperTheory_ConvolutionTheory_C_opBasics
import Theorems.hex_db.hex_ec.Thm_UpperTheory_ConvolutionTheory_FX_cheb_bound
import Theorems.hex_e4.hex_21.Thm_UpperTheory_ConvolutionTheory_K_commProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.KT.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lE
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lF
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lFi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lH
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lHi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK0
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK1
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZ
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_tC
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofIrreducible
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofSummand
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeCusp
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeModular
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coeffLin_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_finProj
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.coe_pullL
attribute [local simp] GroundTheory.Automorphic.Whittaker.sigmaRes_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


section
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
section SlopeTestRemainingChoices
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem cheb_cont (η : ℝ) (m : ℕ) : Continuous (cheb η m) := by
  unfold cheb
  exact (Polynomial.continuous _).comp (by fun_prop)
private theorem ev_cheb {K : Type} [Field K] [NumberField K] {n : ℕ} (ψ : PR K n →+* (H →L[ℂ] H))
    (hc : ∀ c : ℂ, ψ (C (C c)) = c • 1) (A : H →L[ℂ] H) (hA : ψ (C (X none)) = A) (hsa : IsSelfAdjoint A)
    (η : ℝ) (m : ℕ) : ψ (chebP η m) = fcalc (cheb η m) A := by
  have e1 : fcalc (fun x : ℝ => 2 * x / η - 1) A = ((2 / η : ℝ) : ℂ) • A - 1 := by
    unfold fcalc
    have : (fun x : ℝ => 2 * x / η - 1) = fun x : ℝ => (2 / η) • x - 1 := by
      funext x; simp only [smul_eq_mul]; ring
    rw [this, cfc_sub _ _ A, cfc_smul (2 / η) (fun x : ℝ => x) A, cfc_id' ℝ A, cfc_const_one ℝ A]
    rfl
  have e2 : fcalc (cheb η m) A =
      Polynomial.aeval (((2 / η : ℝ) : ℂ) • A - 1) (Polynomial.Chebyshev.T ℝ m) := by
    rw [← e1]
    unfold fcalc
    rw [← cfc_polynomial (R := ℝ) (Polynomial.Chebyshev.T ℝ m) (cfc (fun x : ℝ => 2 * x / η - 1) A),
      ← cfc_comp' (fun y => (Polynomial.Chebyshev.T ℝ m).eval y) (fun x : ℝ => 2 * x / η - 1) A]
    rfl
  let φ : MvPolynomial (Option (Ix K n)) ℂ →ₐ[ℤ] (H →L[ℂ] H) := (ψ.comp C).toIntAlgHom
  have e3 : ψ (chebP η m) = φ (Polynomial.aeval (C ((2 / η : ℝ) : ℂ) * X none - 1 : MvPolynomial (Option (Ix K n)) ℂ)
      (Polynomial.Chebyshev.T ℤ m)) := by
    unfold chebP
    rw [← Polynomial.Chebyshev.map_T (algebraMap ℤ ℂ), Polynomial.aeval_map_algebraMap]
    rfl
  have e4 : φ (C ((2 / η : ℝ) : ℂ) * X none - 1) = ((2 / η : ℝ) : ℂ) • A - 1 := by
    rw [map_sub, map_mul, map_one]
    show ψ (C (C _)) * ψ (C (X none)) - 1 = _
    rw [hc, hA, smul_mul_assoc, one_mul]
  rw [e3, ← Polynomial.aeval_algHom_apply, e4, e2, ← Polynomial.Chebyshev.map_T (algebraMap ℤ ℝ),
    Polynomial.aeval_map_algebraMap]
private theorem fcalc_norm_le (A : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) (φ : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ c) : ‖fcalc φ A‖ ≤ c := by
  unfold fcalc
  refine norm_cfc_le hc fun x hx => h x ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
  rcases subsingleton_or_nontrivial (H →L[ℂ] H) with hs | hs
  · simp [spectrum.of_subsingleton] at hx
  · exact (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans h1)
private theorem off_est (A Q W P : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) (hQ : Commute A Q) (hW : Commute W P)
    (hP : ‖1 - P‖ ≤ 1) (η c : ℝ) (hc : 0 ≤ c) (t χ : ℝ → ℝ) (ht : Continuous t) (hχ : Continuous χ)
    (ht1 : ∀ x ∈ Set.Icc 0 η, |t x| ≤ 1) (ht2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t x| ≤ c)
    (hχ1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ2 : ∀ x ≥ η, χ x = 1) :
    ‖fcalc t A * Q * W * (1 - P)‖ ≤ ‖W‖ * (‖Q‖ + c * ‖Q * (fcalc χ A * (1 - P))‖) := by
  have hsa : IsSelfAdjoint A := isSelfAdjoint_of_nonneg h0
  have hcm : Commute (fcalc χ A) Q := hQ.cfc_real χ
  have e1 : fcalc t A = fcalc (fun x => t x * (1 - χ x)) A + fcalc t A * fcalc χ A := by
    unfold fcalc
    rw [← cfc_mul t χ A, ← cfc_add A _ _]
    congr 1
    funext x; ring
  have n1 : ‖fcalc (fun x => t x * (1 - χ x)) A‖ ≤ 1 := by
    refine fcalc_norm_le A h0 h1 _ 1 zero_le_one fun x hx => ?_
    rcases le_total x η with h | h
    · rw [abs_mul]
      have : |1 - χ x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hχ1 x]
      exact mul_le_one₀ (ht1 x ⟨hx.1, h⟩) (abs_nonneg _) this
    · simp [hχ2 x h]
  have n2 := fcalc_norm_le A h0 h1 t c hc ht2
  have hW' : W * (1 - P) = (1 - P) * W := ((Commute.one_right W).sub_right hW).eq
  have e2 : fcalc t A * Q * W * (1 - P) =
      (fcalc (fun x => t x * (1 - χ x)) A * (Q * (1 - P)) + fcalc t A * (Q * (fcalc χ A * (1 - P)))) * W := by
    rw [mul_assoc _ W, hW', ← mul_assoc]
    congr 1
    conv_lhs => rw [e1]
    rw [add_mul, add_mul, mul_assoc (fcalc t A), hcm.eq]
    simp only [mul_assoc]
  rw [e2, mul_comm ‖W‖]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _))
  · calc _ ≤ 1 * (‖Q‖ * 1) := (norm_mul_le _ _).trans
          (mul_le_mul n1 ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))) (norm_nonneg _) zero_le_one)
      _ = ‖Q‖ := by ring
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right n2 (norm_nonneg _))
omit [CompleteSpace H] in
private theorem norm_pow_le_clm (U : H →L[ℂ] H) (j : ℕ) : ‖U ^ j‖ ≤ ‖U‖ ^ j := by
  rcases j with _ | j
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' U j.succ_pos
private theorem prj_facts (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) :
    (∀ v, prj V v ∈ V) ∧ (∀ v ∈ V, prj V v = v) ∧ IsSelfAdjoint (prj V) := by
  have hc : V.topologicalClosure = V := hV.submodule_topologicalClosure_eq
  have hm : ∀ v, v ∈ V.topologicalClosure ↔ v ∈ V := fun v => by rw [hc]
  exact ⟨fun v => (hm _).1 (Submodule.starProjection_apply_mem _ v),
    fun v hv => Submodule.starProjection_eq_self_iff.2 ((hm _).2 hv), isSelfAdjoint_starProjection _⟩
private theorem pres_of_comm (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) (T : H →L[ℂ] H)
    (h : T * prj V = prj V * T) : ∀ v ∈ V, T v ∈ V := by
  intro v hv
  obtain ⟨a1, a2, -⟩ := prj_facts V hV
  have := congrArg (fun S : H →L[ℂ] H => S v) h
  simp only [ContinuousLinearMap.mul_apply, a2 v hv] at this
  rw [this]; exact a1 _
private theorem eig_pres (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) (A T : H →L[ℂ] H) (x : ℝ)
    (h : Commute T (prj V)) (hA : Commute T A) : ∀ v ∈ eigIn V A x, T v ∈ eigIn V A x := by
  intro v hv
  refine ⟨pres_of_comm V hV T h.eq v hv.1, ?_⟩
  have h2 : A v = (x : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv.2
  refine Module.End.mem_eigenspace_iff.2 ?_
  have := congrArg (fun S : H →L[ℂ] H => S v) hA.eq
  simp only [ContinuousLinearMap.mul_apply, h2, map_smul] at this
  exact this.symm
private theorem trOn_scalar (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) (A Q B : H →L[ℂ] H) (x : ℝ) (a : ℂ)
    (hsa : IsSelfAdjoint A) (hAV : Commute A (prj V)) (hQV : Commute Q (prj V)) (hQA : Commute Q A)
    [FiniteDimensional ℂ (eigIn V A x)] (hQ : ∀ v ∈ eigIn V A x, Q v = a • v) :
    trOn (eigIn V A x) (A * Q * B) = x * a * trOn (eigIn V A x) B := by
  have hE : IsClosed (eigIn V A x : Set H) := (eigIn V A x).closed_of_finiteDimensional
  obtain ⟨a1, a2, a3⟩ := prj_facts _ hE
  obtain ⟨-, -, b3⟩ := prj_facts _ hV
  have hc : (eigIn V A x).topologicalClosure = eigIn V A x := hE.submodule_topologicalClosure_eq
  have hT1 : Commute (A * Q) (prj V) := hAV.mul_left hQV
  have hT2 : Commute (A * Q) A := (Commute.refl A).mul_left hQA
  have hcomm : (A * Q) ∘L prj (eigIn V A x) = prj (eigIn V A x) ∘L (A * Q) := by
    refine K.commProj _ _ ?_ ?_
    · rw [hc]; exact eig_pres V hV A _ x hT1 hT2
    · rw [hc]
      refine eig_pres V hV A _ x ?_ ?_
      · have := hT1.star_star
        rwa [b3.star_eq] at this
      · have := hT2.star_star
        rwa [hsa.star_eq] at this
  have e : prj (eigIn V A x) ∘L (A * Q * B) ∘L prj (eigIn V A x) =
      ((x : ℂ) * a) • (prj (eigIn V A x) ∘L B ∘L prj (eigIn V A x)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun S : H →L[ℂ] H => S (B (prj (eigIn V A x) v))) hcomm
    have hm := a1 (B (prj (eigIn V A x) v))
    have h2 : A (prj (eigIn V A x) (B (prj (eigIn V A x) v))) = (x : ℂ) • _ := Module.End.mem_eigenspace_iff.1 hm.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] at h1 ⊢
    rw [← h1, hQ _ hm, map_smul, h2, smul_smul, mul_comm]
  unfold trOn
  rw [e]
  unfold trace
  simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
  exact tsum_mul_left
private theorem final_arith (C τ u q r k zN zN' x y : ℝ) (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hk : 0 ≤ k) (hz : 1 ≤ zN) (hz' : 0 ≤ zN') (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ u * (q + k * r)) (hy : y ≤ k * q * u) :
    C * zN * x + C * zN' * y + 1 * (q * u * τ) ≤ (|C| + τ) * u * (zN * (q + k * r) + k * zN' * q) := by
  have hz0 : 0 ≤ zN := zero_le_one.trans hz
  have h1 : C * zN * x ≤ |C| * zN * (u * (q + k * r)) := by
    have := le_abs_self C
    gcongr
  have h2 : C * zN' * y ≤ |C| * zN' * (k * q * u) := by
    have := le_abs_self C
    gcongr
  have h3 : q ≤ zN * (q + k * r) + k * zN' * q := by
    have a : 0 ≤ k * r := by positivity
    have b : 0 ≤ k * zN' * q := by positivity
    nlinarith
  have h4 : τ * u * q ≤ τ * u * (zN * (q + k * r) + k * zN' * q) := by gcongr
  nlinarith
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
set_option maxHeartbeats 1600000
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
namespace UpperTheory.ConvolutionTheory.Ci
theorem _root_.solution :
    K.Kern2 → PolyBdAll → SmoothDecay → DecayTraceClass → CuspTrBand → CuspidalMultiplicityOneTotallyComplex → EvEx → OneSide := by
  intro hK hPB hSD hDT hCB hMO hEv K _ _ _ n l hn μ _ θ 𝔰 ev hev hin
  obtain ⟨h0, h1, -, -⟩ := hEv K n hn μ 𝔰.toAmp
  have da := hSD K n μ 𝔰.a 𝔰.a_smooth
  have dg := hSD K n μ _ 𝔰.g_smooth
  obtain ⟨N, hN⟩ := hK K n μ θ 𝔰.a 𝔰.g (hPB K n μ _) da (hPB K n μ _) dg
  refine ⟨N, fun η hη hη1 χ hχ hχ1 hχ2 => ?_⟩
  have hsa : IsSelfAdjoint 𝔰.toAmp.A := isSelfAdjoint_of_nonneg h0
  have hPc : prj (cuspidalL2 μ) = Pc μ := by
    unfold prj Pc
    congr 1
    exact (isClosed_cuspidalL2 μ).submodule_topologicalClosure_eq
  have hcP : ∀ T, Inner μ T → Commute T (Pc μ) := fun T hT => by
    rw [← hPc]; exact hT _ (isClosed_cuspidalL2 μ) (isInvariant_cuspidalL2 μ)
  have hcV : ∀ T, Inner μ T → ∀ V, IsSummand μ V → Commute T (prj V) := fun T hT V hV => hT _ hV.closed hV.inv
  have hAin : Inner μ 𝔰.toAmp.A := hev.amp ▸ hin _
  have hQA : ∀ Q, Commute (ev Q) 𝔰.toAmp.A := fun Q => hev.amp ▸ (Commute.all Q _).map ev
  have hcomp : IsCompactOperator (𝔰.toAmp.A ∘L Pc μ) := by
    rw [← hPc, ← 𝔰.a_op]; exact (opBasics K n μ 𝔰.a).2.2
  obtain ⟨s, hs1, hs2, hs3⟩ := hCB K n μ θ (hMO K n μ) 𝔰.toAmp.A h0
    (fun V hV => pres_of_comm V hV.closed _ (hcV _ hAin V hV).eq) hcomp η hη
  refine ⟨s, hs1, hs2, fun N' => ?_⟩
  obtain ⟨C₀, hC⟩ := hN N'
  have htc : IsTraceClass (Pc μ * (𝔰.toAmp.A * Rop μ 𝔰.g) * Pc μ) := by
    have := hDT K n μ 𝔰.a 𝔰.g 1 da dg (Commute.one_left (Pc μ)).eq
    rw [𝔰.a_op] at this
    exact this
  refine ⟨|C₀| + (traceNorm (Pc μ * (𝔰.toAmp.A * Rop μ 𝔰.g) * Pc μ)).toReal, fun Q a ha m j Z f hZ hf => ?_⟩
  obtain ⟨hb1, hb2, -⟩ := FX.cheb_bound η m hη hη1
  have hk : 0 ≤ (4 / η) ^ m := by positivity
  have hch : ev (chebP η m * Q) = fcalc (cheb η m) 𝔰.toAmp.A * ev Q := by
    rw [map_mul, ev_cheb ev hev.const _ hev.amp hsa]
  have hUP : Commute (𝔰.Uq 0 ^ j) (Pc μ) := (hcP _ (𝔰.Uq_inner 0)).pow_left j
  have hUA : Commute (𝔰.Uq 0 ^ j) 𝔰.toAmp.A := (𝔰.Uq_amp 0).pow_left j
  have hMP : Commute (ev (chebP η m * Q) * 𝔰.Uq 0 ^ j) (Pc μ) := (hcP _ (hin _)).mul_left hUP
  have k1 := hC f (ev (chebP η m * Q) * 𝔰.Uq 0 ^ j) Z hZ hMP.eq (by rw [𝔰.a_op]; exact hf.1) hf.2
  have hP : ‖1 - Pc μ‖ ≤ 1 := by
    have : 1 - Pc μ = (cuspidalL2 μ)ᗮ.starProjection := by
      unfold Pc
      rw [Submodule.starProjection_orthogonal]; rfl
    rw [this]
    exact Submodule.starProjection_norm_le _
  have hu := norm_pow_le_clm (𝔰.Uq 0) j
  have k2 := off_est 𝔰.toAmp.A (ev Q) (𝔰.Uq 0 ^ j) (Pc μ) h0 h1 (hQA Q).symm hUP hP η _ hk (cheb η m) χ (cheb_cont η m) hχ
    hb1 hb2 hχ1 hχ2
  have k2' := k2.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [← hch] at k2'
  have k3 : ‖ev (chebP η m * Q) * 𝔰.Uq 0 ^ j‖ ≤ (4 / η) ^ m * ‖ev Q‖ * ‖𝔰.Uq 0‖ ^ j := by
    rw [hch]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hu (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (fcalc_norm_le _ h0 h1 _ _ hk hb2) (norm_nonneg _)
  have eT : Pc μ * (𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) * Pc μ =
      (ev Q * 𝔰.Uq 0 ^ j) * (Pc μ * (𝔰.toAmp.A * Rop μ 𝔰.g) * Pc μ) := by
    have c1 : Commute (ev Q * 𝔰.Uq 0 ^ j) (Pc μ * 𝔰.toAmp.A) :=
      ((hcP _ (hin Q)).mul_left hUP).mul_right ((hQA Q).mul_left hUA)
    calc _ = (Pc μ * 𝔰.toAmp.A) * (ev Q * 𝔰.Uq 0 ^ j) * (Rop μ 𝔰.g * Pc μ) := by simp only [mul_assoc]
      _ = _ := by rw [← c1.eq]; simp only [mul_assoc]
  have hTt : IsTraceClass (Pc μ * (𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) * Pc μ) := by
    rw [eT]; exact htc.comp_left _
  have hTn : (traceNorm (Pc μ * (𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) * Pc μ)).toReal ≤
      ‖ev Q‖ * ‖𝔰.Uq 0‖ ^ j * (traceNorm (Pc μ * (𝔰.toAmp.A * Rop μ 𝔰.g) * Pc μ)).toReal := by
    rw [eT]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top htc.ne) (traceNorm_comp_left_le _ _)).trans ?_
    rw [ENNReal.toReal_mul, toReal_enorm]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
      ENNReal.toReal_nonneg
  have k4 := hs3 (cheb η m) 1 (𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) (cheb_cont η m) zero_le_one hb1
    (fun V hV v hv => pres_of_comm V hV.closed (𝔰.toAmp.A * ev Q * 𝔰.Uq 0 ^ j)
      (((hcV _ hAin V hV).mul_left (hcV _ (hin Q) V hV)).mul_left ((hcV _ (𝔰.Uq_inner 0) V hV).pow_left j)).eq _
      ((opBasics K n μ 𝔰.g).1 V hV v hv)) hTt
  have e1 : cuspTr μ θ f = trace (Pc μ ∘L fcalc (cheb η m) 𝔰.toAmp.A ∘L
      (𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) ∘L θ.U ∘L Pc μ) := by
    have c : Commute (fcalc (cheb η m) 𝔰.toAmp.A) 𝔰.toAmp.A := (Commute.refl _).cfc_real _
    unfold cuspTr
    rw [hf.1, hch]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc]
    rw [← mul_assoc 𝔰.toAmp.A, ← c.eq, mul_assoc]
  have e2 : ∑ p ∈ s, (cheb η m p.1 : ℂ) * (p.1 * a p *
      trOn (eigIn p.2 𝔰.toAmp.A p.1) ((𝔰.Uq 0 ^ j) ∘L Rop μ 𝔰.g ∘L θ.U)) =
      ∑ p ∈ s, (cheb η m p.1 : ℂ) * trOn (eigIn p.2 𝔰.toAmp.A p.1)
        ((𝔰.toAmp.A * ev Q * (𝔰.Uq 0 ^ j * Rop μ 𝔰.g)) ∘L θ.U) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hV := ((hs1 p).1 hp).2.1
    haveI := hs2 p hp
    rw [← trOn_scalar p.2 hV.closed 𝔰.toAmp.A (ev Q) _ p.1 (a p) hsa (hcV _ hAin _ hV) (hcV _ (hin Q) _ hV) (hQA Q) (ha p hp)]
    rfl
  rw [e2]
  rw [← e1] at k4
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cuspTr μ θ f) _).trans
    ((add_le_add k1 (k4.trans (mul_le_mul_of_nonneg_left hTn zero_le_one))).trans ?_)
  exact final_arith _ _ _ _ _ _ _ _ _ _ ENNReal.toReal_nonneg (by positivity) (norm_nonneg _) (norm_nonneg _) hk
    (one_le_pow₀ hZ) (by have := zero_le_one.trans hZ; positivity) (norm_nonneg _) (norm_nonneg _) k2' k3
end UpperTheory.ConvolutionTheory.Ci
