-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Ci.ciOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:53:32.96429+00:00
-- url     : https://prove2.me/submissions/bbbd84d5-f5f4-4456-888b-cc7417f1cd49

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_9b.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PowLeExpEventually
import Definitions.hex_25.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Degree
import Definitions.hex_5d.hex_53.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_AbsDAtTop
import Definitions.hex_7a.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_SideEst
import Definitions.hex_d7.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TotalDegreeAevalLe
import Definitions.hex_75.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TrOnBot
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
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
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
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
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
import Theorems.hex_cd.hex_f4.Thm_UpperTheory_ConvolutionTheory_Ci_abs
import Theorems.hex_be.hex_44.Thm_UpperTheory_ConvolutionTheory_Ci_bdLem
import Theorems.hex_20.hex_c7.Thm_UpperTheory_ConvolutionTheory_Ci_sideEst
import Theorems.hex_b7.hex_f9.Thm_UpperTheory_ConvolutionTheory_FX_degree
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
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
private theorem UpperTheory.ConvolutionTheory.Ci.finSplit {A B : Type} (x : ℝ) (PE : A → Prop) (PF : B → Prop)
    (Q : (ℝ × A) ⊕ (ℝ × B) → Prop) (hE : ∀ y, Q (Sum.inl y) ↔ y.1 = x ∧ PE y.2)
    (hF : ∀ y, Q (Sum.inr y) ↔ y.1 = x ∧ PF y.2) (hfin : {i | Q i}.Finite) (τ : (ℝ × A) ⊕ (ℝ × B) → ℂ) :
    {V | PF V}.Finite ∧ ∑ᶠ i ∈ {i | Q i}, τ i =
      (∑ᶠ V ∈ {V | PE V}, τ (Sum.inl (x, V))) + ∑ᶠ V ∈ {V | PF V}, τ (Sum.inr (x, V)) := by
  have iE : Function.Injective fun V : A => (Sum.inl (x, V) : (ℝ × A) ⊕ (ℝ × B)) := fun V W h => by simpa using h
  have iF : Function.Injective fun V : B => (Sum.inr (x, V) : (ℝ × A) ⊕ (ℝ × B)) := fun V W h => by simpa using h
  have hS : {i | Q i} = (fun V : A => (Sum.inl (x, V) : (ℝ × A) ⊕ (ℝ × B))) '' {V | PE V} ∪
      (fun V : B => (Sum.inr (x, V) : (ℝ × A) ⊕ (ℝ × B))) '' {V | PF V} := by
    ext i
    rcases i with ⟨a, V⟩ | ⟨a, V⟩
    · simp only [Set.mem_setOf_eq, hE, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨rfl, h⟩; exact Or.inl ⟨V, h, rfl⟩
      · rintro (⟨W, h, e⟩ | ⟨W, h, e⟩)
        · cases e; exact ⟨rfl, h⟩
        · cases e
    · simp only [Set.mem_setOf_eq, hF, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨rfl, h⟩; exact Or.inr ⟨V, h, rfl⟩
      · rintro (⟨W, h, e⟩ | ⟨W, h, e⟩)
        · cases e
        · cases e; exact ⟨rfl, h⟩
  rw [hS] at hfin ⊢
  rw [Set.finite_union] at hfin
  refine ⟨Set.Finite.of_finite_image hfin.2 iF.injOn, ?_⟩
  rw [finsum_mem_union _ hfin.1 hfin.2, finsum_mem_image iE.injOn, finsum_mem_image iF.injOn]
  rw [Set.disjoint_left]
  rintro _ ⟨V, -, rfl⟩ ⟨W, -, e⟩
  cases e
private theorem UpperTheory.ConvolutionTheory.Ci.abs2 {A B : Type} (τE : ℝ × A → ℕ → ℂ) (τF : ℝ × B → ℕ → ℂ) (actE : ℝ × A → Prop)
    (actF : ℝ × B → Prop) (gE : A → Prop) (gF : B → Prop) (c : ℂ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (p : ℕ) (hp : 0 < p)
    (cE cF : ℝ) (d : ℕ → ℕ) (hd : Tendsto (fun j : ℕ => (d j : ℝ) / j) atTop (𝓝 0))
    (hd' : ∀ B : ℝ, ∀ᶠ j : ℕ in atTop, Real.exp (B * j) ≤ (d j).factorial)
    (eE : ∀ i, actE i → 0 < i.1 → ∃ (s : Finset ℂ) (c : ℂ → ℂ), 0 ∉ s ∧ ∀ᶠ j : ℕ in atTop, τE i j = ∑ ζ ∈ s, c ζ * ζ ^ j)
    (eF : ∀ i, actF i → 0 < i.1 → ∃ (s : Finset ℂ) (c : ℂ → ℂ), 0 ∉ s ∧ ∀ᶠ j : ℕ in atTop, τF i j = ∑ ζ ∈ s, c ζ * ζ ^ j)
    (main : ∀ η : ℝ, 0 < η → η < x → ∃ (sE : Finset (ℝ × A)) (sF : Finset (ℝ × B)) (uE : ℝ × A → ℕ → ℂ)
      (uF : ℝ × B → ℕ → ℂ) (w : ℝ → ℂ), w x ≠ 0 ∧ (∀ y, y ∈ sE ↔ η < y.1 ∧ actE y) ∧ (∀ y, y ∈ sF ↔ η < y.1 ∧ actF y) ∧
      (∀ y ∈ sE, (gE y.2 → Tendsto (uE y) atTop (𝓝 (w y.1))) ∧ (¬ gE y.2 → Tendsto (uE y) atTop (𝓝 0))) ∧
      (∀ y ∈ sF, (gF y.2 → Tendsto (uF y) atTop (𝓝 (w y.1))) ∧ (¬ gF y.2 → Tendsto (uF y) atTop (𝓝 0))) ∧
      ∀ (N : ℝ) (s₀ : ℕ), ∃ ME MF : ℝ, 0 ≤ ME ∧ 0 ≤ MF ∧ ∀ᶠ j : ℕ in atTop, ∀ m ≤ s₀, ∀ m' ≤ s₀, ∃ z : ℂ,
        ‖c * z - ∑ y ∈ sE, uE y (d j) * (y.1 : ℂ) ^ d j * (cheb η (j / p + m) y.1 : ℂ) * τE y (j + m')‖ ≤
          ME ^ (d j + 1) * (Real.exp (cE * j) * (1 + (4 / η) ^ (j / p) / (d j).factorial) + (4 / η) ^ (j / p) * Real.exp (-N * j)) ∧
        ‖z - ∑ y ∈ sF, uF y (d j) * (y.1 : ℂ) ^ d j * (cheb η (j / p + m) y.1 : ℂ) * τF y (j + m')‖ ≤
          MF ^ (d j + 1) * (Real.exp (cF * j) * (1 + (4 / η) ^ (j / p) / (d j).factorial) + (4 / η) ^ (j / p) * Real.exp (-N * j))) :
    ∀ᶠ j : ℕ in atTop, ∑ᶠ V ∈ {V | actE (x, V) ∧ gE V}, τE (x, V) j = c * ∑ᶠ V ∈ {V | actF (x, V) ∧ gF V}, τF (x, V) j := by
  classical
  have key := UpperTheory.ConvolutionTheory.Ci.abs ((ℝ × A) ⊕ (ℝ × B)) (Sum.elim Prod.fst Prod.fst) (Sum.elim τE fun y j => -c * τF y j)
    (Sum.elim actE actF) (Sum.elim (fun y => gE y.2) fun y => gF y.2) x hx hx1 p hp (max cE cF) d hd hd' ?_ ?_
  · obtain ⟨hfin, hev⟩ := key
    filter_upwards [hev] with j hj
    obtain ⟨hF, hs⟩ := UpperTheory.ConvolutionTheory.Ci.finSplit x (fun V => actE (x, V) ∧ gE V) (fun V => actF (x, V) ∧ gF V) _
      (by rintro ⟨a, V⟩; simp only [Sum.elim_inl]; constructor
          · rintro ⟨h1, h2, rfl⟩; exact ⟨rfl, h1, h2⟩
          · rintro ⟨rfl, h1, h2⟩; exact ⟨h1, h2, rfl⟩)
      (by rintro ⟨a, V⟩; simp only [Sum.elim_inr]; constructor
          · rintro ⟨h1, h2, rfl⟩; exact ⟨rfl, h1, h2⟩
          · rintro ⟨rfl, h1, h2⟩; exact ⟨h1, h2, rfl⟩) hfin (fun i => Sum.elim τE (fun y j => -c * τF y j) i j)
    replace hj := hs.symm.trans hj
    simp only [Sum.elim_inl, Sum.elim_inr] at hj
    change ∑ᶠ V ∈ {V | actE (x, V) ∧ gE V}, τE (x, V) j = c * ∑ᶠ V ∈ {V | actF (x, V) ∧ gF V}, τF (x, V) j
    rw [finsum_mem_eq_finite_toFinset_sum _ hF] at hj ⊢
    rw [← Finset.mul_sum] at hj
    linear_combination hj
  · rintro (y | y) h1 h2
    · exact eE y h1 h2
    · obtain ⟨s, e, h0, h⟩ := eF y h1 h2
      refine ⟨s, fun ζ => -c * e ζ, h0, ?_⟩
      filter_upwards [h] with j hj
      simp only [Sum.elim_inr, hj, Finset.mul_sum, mul_assoc]
  · intro η h0 h1
    obtain ⟨sE, sF, uE, uF, w, hw, hsE, hsF, huE, huF, hb⟩ := main η h0 h1
    refine ⟨sE.disjSum sF, Sum.elim uE uF,
      Sum.elim (fun y => if gE y.2 then w y.1 else 0) fun y => if gF y.2 then w y.1 else 0, w x, hw, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (y | y)
      · simpa using hsE y
      · simpa using hsF y
    · rintro (y | y) hy
      · have := huE y (by simpa using hy)
        by_cases hg : gE y.2
        · simpa [hg] using this.1 hg
        · simpa [hg] using this.2 hg
      · have := huF y (by simpa using hy)
        by_cases hg : gF y.2
        · simpa [hg] using this.1 hg
        · simpa [hg] using this.2 hg
    · rintro (y | y) - hg ha
      · simp only [Sum.elim_inl] at hg ha ⊢
        rw [if_pos hg, ha]
      · simp only [Sum.elim_inr] at hg ha ⊢
        rw [if_pos hg, ha]
    · rintro (y | y) - hg
      · simp only [Sum.elim_inl] at hg ⊢
        rw [if_neg hg]
      · simp only [Sum.elim_inr] at hg ⊢
        rw [if_neg hg]
    · intro N s₀
      obtain ⟨ME, MF, hME, hMF, hev⟩ := hb N s₀
      refine ⟨ME + (1 + ‖c‖) * MF, ?_⟩
      filter_upwards [hev] with j hj m hm m' hm'
      obtain ⟨z, h2, h3⟩ := hj m hm m' hm'
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      set SE := ∑ y ∈ sE, uE y (d j) * (y.1 : ℂ) ^ d j * (cheb η (j / p + m) y.1 : ℂ) * τE y (j + m') with hSE
      set SF := ∑ y ∈ sF, uF y (d j) * (y.1 : ℂ) ^ d j * (cheb η (j / p + m) y.1 : ℂ) * τF y (j + m') with hSF
      have e1 : ∑ y ∈ sF, uF y (d j) * (y.1 : ℂ) ^ d j * (cheb η (j / p + m) y.1 : ℂ) * (-c * τF y (j + m')) = -c * SF := by
        rw [hSF, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1]
      set Er := Real.exp (max cE cF * j) * (1 + (4 / η) ^ (j / p) / (d j).factorial) + (4 / η) ^ (j / p) * Real.exp (-N * j)
        with hEr
      have mono : ∀ e : ℝ, e ≤ max cE cF →
          Real.exp (e * j) * (1 + (4 / η) ^ (j / p) / (d j).factorial) + (4 / η) ^ (j / p) * Real.exp (-N * j) ≤ Er := by
        intro e he
        rw [hEr]
        gcongr
      have hEr0 : 0 ≤ Er := by rw [hEr]; positivity
      have h4 : ‖c * z - SE‖ ≤ ME ^ (d j + 1) * Er :=
        h2.trans (mul_le_mul_of_nonneg_left (mono _ (le_max_left _ _)) (by positivity))
      have h5 : ‖z - SF‖ ≤ MF ^ (d j + 1) * Er :=
        h3.trans (mul_le_mul_of_nonneg_left (mono _ (le_max_right _ _)) (by positivity))
      have h6 : ‖c‖ ≤ (1 + ‖c‖) ^ (d j + 1) :=
        (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega))
      have e2 : SE + -c * SF = c * (z - SF) - (c * z - SE) := by ring
      rw [e2]
      calc _ ≤ ‖c * (z - SF)‖ + ‖c * z - SE‖ := norm_sub_le _ _
        _ ≤ (1 + ‖c‖) ^ (d j + 1) * (MF ^ (d j + 1) * Er) + ME ^ (d j + 1) * Er := by
          rw [norm_mul]; gcongr
        _ = (ME ^ (d j + 1) + ((1 + ‖c‖) * MF) ^ (d j + 1)) * Er := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_add_pow_le hME (by positivity) (by omega)) hEr0
private theorem UpperTheory.ConvolutionTheory.Ci.chiEx (η : ℝ) (hη : 0 < η) : ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x ≥ η, χ x = 1) ∧ ∀ x ≤ η / 2, χ x = 0 := by
  refine ⟨fun x => max 0 (min 1 (2 * x / η - 1)), by fun_prop, fun x => ⟨le_max_left _ _, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact max_le zero_le_one (min_le_left _ _)
  · have : 2 ≤ 2 * x / η := by rw [le_div_iff₀ hη]; linarith
    show max 0 (min 1 (2 * x / η - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : 2 * x / η ≤ 1 := by rw [div_le_iff₀ hη]; linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
private theorem UpperTheory.ConvolutionTheory.Ci.degEv (d : ℕ → ℕ) (hd : Tendsto (fun j : ℕ => (d j : ℝ) / j) atTop (𝓝 0)) (p : ℕ) (hp : 0 < p)
    (e : ℕ) : ∀ᶠ j : ℕ in atTop, j / (2 * p) + d j + e ≤ j / p := by
  have h1 := hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * p) by positivity))
  filter_upwards [h1, eventually_ge_atTop (4 * p * e + 1)] with j hj hj'
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  rw [div_lt_div_iff₀ hj0 (by positivity), one_mul] at hj
  have h2 : d j * (4 * p) < j := by exact_mod_cast hj
  have h3 := Nat.div_mul_le_self j (2 * p)
  rw [Nat.le_div_iff_mul_le hp]
  nlinarith
private theorem UpperTheory.ConvolutionTheory.Ci.trOn_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : trOn ⊥ T = 0 := by
  have : prj (⊥ : Submodule ℂ H) = 0 := by
    ext v
    have h := Submodule.starProjection_apply_mem (⊥ : Submodule ℂ H).topologicalClosure v
    have hb : (⊥ : Submodule ℂ H).topologicalClosure = ⊥ := IsClosed.submodule_topologicalClosure_eq (by simp)
    have h2 : ∀ z : H, z ∈ (⊥ : Submodule ℂ H).topologicalClosure → z = 0 := fun z hz => by rwa [hb, Submodule.mem_bot] at hz
    exact h2 _ h
  rw [trOn, this]
  simp [trace]
private theorem UpperTheory.ConvolutionTheory.Ci.eig_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (x : ℝ) (hx : 1 < x) : eigIn V A x = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨-, hv⟩
  have h : A v = (x : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
  have h1 := A.le_opNorm v
  rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v, norm_nonneg A]
  exact norm_le_zero_iff.1 h2
private theorem UpperTheory.ConvolutionTheory.Ci.ptCard {K : Type} [Field K] [NumberField K] {n : ℕ} (b : Datum K n) (S : Set (Pl K)) (Λ) (t)
    (h : b.Pt S Λ t) : ∀ w ∉ S, (t w).card = n := by
  obtain ⟨lam, m, B, h1, -, h3⟩ := h
  intro w hw
  rw [h3 w hw, Multiset.card_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) b.sum
  rw [Multiset.card_map]
  exact ((h1 i).2 w hw).1
private theorem UpperTheory.ConvolutionTheory.Ci.valCongr {K : Type} [Field K] [NumberField K] {n : ℕ} (x : ℝ) (Λ) (t t' : Pl K → Multiset ℂ)
    (S : Set (Pl K)) (h : ∀ w ∉ S, t w = t' w) (P : PR K n) (hP : ∀ y ∈ P.vars, y.1 ∉ S) : val x Λ t P = val x Λ t' P :=
  eval₂Hom_congr' rfl (fun y hy _ => by rw [hval, hval, h _ (hP y hy)]) rfl
private theorem UpperTheory.ConvolutionTheory.Ci.valC {K : Type} [Field K] [NumberField K] {n : ℕ} (x : ℝ) (Λ) (t : Pl K → Multiset ℂ)
    (γ : MvPolynomial (Pl K × Fin n) ℂ) : val x Λ t (map C γ : PR K n) = eval (hval t) γ := by
  rw [val, coe_eval₂Hom, eval₂_map]
  change _ = eval₂ (RingHom.id ℂ) _ _
  congr 1
  ext c
  simp
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
set_option maxHeartbeats 1600000
namespace UpperTheory.ConvolutionTheory.Ci
theorem _root_.solution :
    TrExp → EvVal → ValBc → KillEx → KfBc → TruncSpec → SepPoly → OneSide → EvEx → Kill → CI := by
  classical
  intro hT hV hB hKE hKB hTS hSP hOS hEv hKl F E _ _ _ _ _ _ _ n l hn hl μE _ μF _ θ 𝔢 𝔣 c hG Λ t hΛ ht hoff x hx
  obtain ⟨hS, p, C₀, hp, hG⟩ := hG
  obtain ⟨e0, e1, -, evE, hevE, hinE⟩ := hEv E n hn μE 𝔢.toAmp
  obtain ⟨f0, f1, -, evF, hevF, hinF⟩ := hEv F n hn μF 𝔣.toAmp
  rcases lt_or_ge 1 x with hx1 | hx1
  · refine Eventually.of_forall fun j => ?_
    simp only [Side.tr, eig_bot _ _ e1 x hx1, eig_bot _ _ f1 x hx1, trOn_bot, finsum_zero, mul_zero]
  have bE := bdLem E n
  have msE := (bE ∅ ∅ 0 0 0 0 0 0).2.2.2
  have msF := (bdLem F n ∅ ∅ 0 0 0 0 0 0).2.2.2
  obtain ⟨L, rfl⟩ := msE Λ hΛ
  obtain ⟨cE, hsE⟩ := sideEst hOS hV hTS E n l hn μE θ 𝔢 evE hevE hinE C₀
  obtain ⟨cF, hsF⟩ := sideEst hOS hV hTS F n l hn μF (Twist.id μF) 𝔣 evF hevF hinF C₀
  obtain ⟨d, hd, hd'⟩ := FX.degree
  have key := abs2
    (fun (y : ℝ × Submodule ℂ (LL μE)) j => trOn (eigIn y.2 𝔢.toAmp.A y.1) ((𝔢.Uq 0 ^ j) ∘L Rop μE 𝔢.g ∘L θ.U))
    (fun (y : ℝ × Submodule ℂ (LL μF)) j => trOn (eigIn y.2 𝔣.toAmp.A y.1) ((𝔣.Uq 0 ^ j) ∘L Rop μF 𝔣.g ∘L (Twist.id μF).U))
    (fun y => IsSummand μE y.2 ∧ y.2.map (θ.U : LL μE →ₗ[ℂ] LL μE) = y.2 ∧ eigIn y.2 𝔢.toAmp.A y.1 ≠ ⊥)
    (fun y => IsSummand μF y.2 ∧ y.2.map ((Twist.id μF).U : LL μF →ₗ[ℂ] LL μF) = y.2 ∧ eigIn y.2 𝔣.toAmp.A y.1 ≠ ⊥)
    (fun V => At μE 𝔢.S V (msOf L) t)
    (fun V => ∃ Λ' t', At μF 𝔣.S V Λ' t' ∧ msOf L = bcInf Λ' ∧ ∀ w ∉ 𝔢.S, t w = bcSat t' w)
    c x hx hx1 (2 * p) (by omega) cE cF d hd hd' ?_ ?_ ?_
  · filter_upwards [key] with j hj
    unfold Side.tr
    convert hj using 1
    · refine finsum_mem_inter_support_eq' _ _ _ fun V hV0 => ?_
      have : eigIn V 𝔢.toAmp.A x ≠ ⊥ := fun h => hV0 (by simp only [h, trOn_bot])
      exact ⟨fun h => ⟨⟨h.1, h.2.1, this⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
    · congr 1
      refine finsum_mem_inter_support_eq' _ _ _ fun V hV0 => ?_
      have : eigIn V 𝔣.toAmp.A x ≠ ⊥ := fun h => hV0 (by simp only [h, trOn_bot])
      exact ⟨fun h => ⟨⟨h.1, h.2.1, this⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
  · intro y hy h0
    have hη : 0 < min (y.1 / 2) 1 := lt_min (by linarith) one_pos
    obtain ⟨χ, c1, c2, c3, -⟩ := chiEx _ hη
    obtain ⟨s, s1, s2, -⟩ := hsE _ hη (min_le_right _ _) χ c1 c2 c3
    exact hT E n l hl μE θ 𝔢 y.2 y.1 e0 hy.1 (s2 y ((s1 y).2 ⟨(min_le_left _ _).trans_lt (by linarith), hy⟩))
  · intro y hy h0
    have hη : 0 < min (y.1 / 2) 1 := lt_min (by linarith) one_pos
    obtain ⟨χ, c1, c2, c3, -⟩ := chiEx _ hη
    obtain ⟨s, s1, s2, -⟩ := hsF _ hη (min_le_right _ _) χ c1 c2 c3
    exact hT F n l hl μF _ 𝔣 y.2 y.1 f0 hy.1 (s2 y ((s1 y).2 ⟨(min_le_left _ _).trans_lt (by linarith), hy⟩))
  intro η h0 h1
  obtain ⟨χ, c1, c2, c3, c4⟩ := chiEx η h0
  have c5 : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (c2 x).1]; exact (c2 x).2
  obtain ⟨sE, conjLinearRankOne, -, sE3⟩ := hsE η h0 (h1.le.trans hx1) χ c1 c2 c3
  obtain ⟨sF, sF1, -, sF3⟩ := hsF η h0 (h1.le.trans hx1) χ c1 c2 c3
  obtain ⟨B, _, b, hb, hk⟩ := hKl E n hn μE 𝔢.toAmp η h0
  obtain ⟨B', _, b', hb', hk'⟩ := hKl F n hn μF 𝔣.toAmp η h0
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦ2⟩ := hKE F E n 𝔢.S 𝔣.S hS B B' b b' hb hb' L t (fun w hw => (ht w hw).1) hoff
  obtain ⟨⟨G, hGen⟩, hTG⟩ := hTS E n 𝔢.S Φ hΦ
  obtain ⟨⟨κ₁, D₁, hκ₁, hBd⟩, hlim, -⟩ := hTG G hGen
  obtain ⟨Φ', G', hΦ', hGen', htr, hev'⟩ := hKB F E n 𝔢.S 𝔣.S hS Φ G hΦ hGen
  have hkill' : ∀ i, Kills 𝔣.S Φ' (b' i) := fun i L' t' hpt => by
    rw [hev' L' t' (ptCard _ _ _ _ hpt)]
    exact hΦ2 i L' t' hpt
  have pE : ∀ y : sE, ∃ Λ t, At μE 𝔢.S y.1.2 Λ t := fun y =>
    have h := (conjLinearRankOne y).1 y.2
    (hV E n hn μE 𝔢.toAmp y.1.2 y.1.1 (h0.trans h.1) h.2.1).1 h.2.2.2
  have pF : ∀ y : sF, ∃ Λ t, At μF 𝔣.S y.1.2 Λ t := fun y =>
    have h := (sF1 y).1 y.2
    (hV F n hn μF 𝔣.toAmp y.1.2 y.1.1 (h0.trans h.1) h.2.1).1 h.2.2.2
  choose ΛE tE hE using pE
  choose ΛF tF hF using pF
  obtain ⟨P₀, κ₂, D₂, hκ₂, hP₀, hP1, hP2⟩ := hSP E n 𝔢.S (msOf L) t
    ({y : sE // ¬ At μE 𝔢.S y.1.2 (msOf L) t} ⊕
      {y : sF // ¬ ∃ Λ' t', At μF 𝔣.S y.1.2 Λ' t' ∧ msOf L = bcInf Λ' ∧ ∀ w ∉ 𝔢.S, t w = bcSat t' w})
    (Sum.elim (fun y => ΛE y.1) fun y => bcInf (ΛF y.1)) (Sum.elim (fun y => tE y.1) fun y => bcSat (tF y.1))
    hΛ (fun w hw => (ht w hw).1)
    (by rintro (y | y) τ
        · exact ((hE y.1).1 τ).1
        · exact ((hF y.1).1 _).1)
    (by rintro (y | y) w hw
        · exact ((hE y.1).2 w hw).1
        · exact (Multiset.card_map _ _).trans ((hF y.1).2 _ (mt (hS w).2 hw)).1)
    (by rintro (y | y) ⟨a1, a2⟩
        · refine y.2 ⟨fun τ => ?_, fun w hw => ?_⟩
          · exact (congrArg (SInf μE y.1.1.2 τ) (congrFun a1 τ)).mpr ((hE y.1).1 τ)
          · exact (congrArg (SSat μE y.1.1.2 w) (a2 w hw)).mpr ((hE y.1).2 w hw)
        · exact y.2 ⟨_, _, hF y.1, a1, a2⟩)
  have hκ : ∀ w ∈ κ₁ ∪ κ₂, w ∉ 𝔢.S := fun w hw => (Finset.mem_union.1 hw).elim (hκ₁ w) (hκ₂ w)
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := hG (κ₁ ∪ κ₂) hκ t (fun w hw => ht w (hκ w hw)) (D₁ + D₂)
  have hPv : ∀ y ∈ (map C γ * P₀ : PR E n).vars, y.1 ∉ 𝔢.S := fun y hy => by
    rcases Finset.mem_union.1 (vars_mul _ _ hy) with h | h
    · exact hκ _ (hγ1 y (vars_map _ _ h))
    · exact hκ₂ _ (hP₀.1 y h)
  have hB0 := hB F E n 0 (fun _ => 0) (fun _ => Multiset.replicate n 0) (map C γ * P₀) (fun _ _ => Multiset.card_replicate _ _)
  have hPv' : ∀ y ∈ (bcPR F (map C γ * P₀ : PR E n)).vars, y.1 ∉ 𝔣.S := fun y hy => by
    obtain ⟨y', h1, h2⟩ := hB0.2.1 y hy
    rw [h2]
    exact mt (hS _).2 (hPv y' h1)
  obtain ⟨uE, uE1, uE2⟩ := sE3 Φ G hΦ hGen (hk evE hevE χ c1 c4 c5 Φ G hΦ hΦ1 hGen) _ hPv
  obtain ⟨uF, uF1, uF2⟩ := sF3 Φ' G' hΦ' hGen' (hk' evF hevF χ c1 c4 c5 Φ' G' hΦ' hkill' hGen') _ hPv'
  have vF : ∀ (V : Submodule ℂ (LL μF)) (a : ℝ) Λ' t', At μF 𝔣.S V Λ' t' →
      val a Λ' t' (bcPR F (map C γ * P₀ : PR E n)) = val a (bcInf Λ') (bcSat t') (map C γ * P₀ : PR E n) :=
    fun V a Λ' t' h => (hB F E n a Λ' t' _ fun y hy => (h.2 _ (mt (hS _).2 (hPv y hy))).1).1
  refine ⟨sE, sF, uE, uF, fun a => a * val a (msOf L) t (map C γ * P₀ : PR E n) * evK L (hval t) Φ, ?_, conjLinearRankOne, sF1, ?_, ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hx.ne') ?_) hΦ0
    rw [map_mul, valC]
    exact mul_ne_zero hγ2 (hP1 x hx.ne')
  · refine fun y hy => ⟨fun hg => uE1 y hy L t hg, fun hg => ?_⟩
    obtain ⟨L', hL'⟩ := msE (ΛE ⟨y, hy⟩) fun τ => ((hE _).1 τ).1
    have := uE1 y hy L' (tE ⟨y, hy⟩) (hL' ▸ hE ⟨y, hy⟩)
    have z : val y.1 (ΛE ⟨y, hy⟩) (tE ⟨y, hy⟩) P₀ = 0 := hP2 (Sum.inl ⟨⟨y, hy⟩, hg⟩) y.1
    rwa [hL', map_mul, z, mul_zero, mul_zero, zero_mul] at this
  · refine fun y hy => ⟨fun hg => ?_, fun hg => ?_⟩
    · obtain ⟨Λ', t', a1, a2, a3⟩ := hg
      obtain ⟨L', rfl⟩ := msF Λ' fun τ => (a1.1 τ).1
      have := uF1 y hy L' t' a1
      rw [vF _ _ _ _ a1, hev' L' t' (fun v hv => (a1.2 v hv).1), ← a2, ← valCongr y.1 _ t _ 𝔢.S a3 _ hPv] at this
      have e : evK (fun y : Ix E n => L' (y.1.comp (algebraMap F E), y.2)) (hval (bcSat t')) Φ = evK L (hval t) Φ := by
        obtain ⟨u, u1, u2⟩ := hlim L t
        obtain ⟨u', u1', u2'⟩ := hlim (fun y : Ix E n => L' (y.1.comp (algebraMap F E), y.2)) (bcSat t')
        have : u' = u := funext fun k => by
          have b1 := u2 1 k
          have b2 := u2' 1 k
          have b3 : msOf (fun y : Ix E n => L' (y.1.comp (algebraMap F E), y.2)) = msOf L := a2.symm
          rw [b3, ← valCongr 1 _ t _ 𝔢.S a3 _ (fun y hy => hκ₁ _ ((hBd k).1 y hy)), b1] at b2
          simpa using b2.symm
        rw [this] at u1'
        exact tendsto_nhds_unique u1' u1
      rwa [e] at this
    · obtain ⟨L', hL'⟩ := msF (ΛF ⟨y, hy⟩) fun τ => ((hF _).1 τ).1
      have := uF1 y hy L' (tF ⟨y, hy⟩) (hL' ▸ hF ⟨y, hy⟩)
      have z : val y.1 (bcInf (ΛF ⟨y, hy⟩)) (bcSat (tF ⟨y, hy⟩)) P₀ = 0 := hP2 (Sum.inr ⟨⟨y, hy⟩, hg⟩) y.1
      rwa [hL', vF _ _ _ _ (hF ⟨y, hy⟩), map_mul, z, mul_zero, mul_zero, zero_mul] at this
  · intro N s₀
    obtain ⟨ME, hME, bdE⟩ := uE2 (2 * p) N s₀
    obtain ⟨MF, hMF, bdF⟩ := uF2 (2 * p) N s₀
    refine ⟨ME, MF, hME, hMF, ?_⟩
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hγ3 evE evF hevE hevF)
    filter_upwards [degEv d hd p hp (s₀ + D₂), eventually_ge_atTop j₀] with j hj hj' m hm m' hm'
    have r1 := (bE κ₁ κ₂ D₁ D₂ (d j) D₂ _ _).1 (hBd (d j)) hP₀
    have r2 := (bE (κ₁ ∪ κ₂) (κ₁ ∪ κ₂) 0 (D₁ + D₂) (j / (2 * p) + m) (d j + D₂) _ _).1
      ((bE (κ₁ ∪ κ₂) ∅ 0 0 0 0 0 0).2.1 η _) r1
    rw [Finset.union_idempotent, zero_add] at r2
    have hdiv : j / p ≤ (j + m') / p := Nat.div_le_div_right (Nat.le_add_right _ _)
    obtain ⟨fE, fF, g1, g2, g3⟩ := hj₀ (j + m') (by omega) _ r2.1 r2.2.1 (fun β => (r2.2.2 β).trans (by omega))
    have q1 : (map C γ * (chebP η (j / (2 * p) + m) * (trunc (d j) G * P₀)) : PR E n) =
        chebP η (j / (2 * p) + m) * (trunc (d j) G * (map C γ * P₀)) := by ring
    rw [q1] at g1 g2
    rw [map_mul (bcPR F), hB0.2.2, map_mul (bcPR F), ← htr] at g2
    refine ⟨twInt (Twist.id μF) fF, ?_, bdF j (d j) m hm m' hm' fF g2⟩
    rw [← g3]
    exact bdE j (d j) m hm m' hm' fE g1
end UpperTheory.ConvolutionTheory.Ci
