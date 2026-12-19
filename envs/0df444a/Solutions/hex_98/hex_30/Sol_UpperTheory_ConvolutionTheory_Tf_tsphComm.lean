-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.tsphComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:29.587042+00:00
-- url     : https://prove2.me/submissions/54191866-14f2-4a6c-8990-0703cc08d782

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_29.hex_2a.Def_GroundTheory_AutomorphicForms_SphericalCommutative
import Definitions.hex_67.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TsphComm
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
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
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
import Theorems.hex_45.hex_90.Thm_GroundTheory_Automorphic_HeckeAlgebra_heckeAct_mul
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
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
import Theorems.hex_07.hex_52.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_nil
import Theorems.hex_af.hex_dc.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordSum_nil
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
import Theorems.hex_82.hex_b6.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_mul_of_mem
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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
import Theorems.hex_78.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_commPrj
import Theorems.hex_c1.hex_3d.Thm_UpperTheory_ConvolutionTheory_Tf_hopBasic
import Theorems.hex_6a.hex_62.Thm_UpperTheory_ConvolutionTheory_Tf_locEmb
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
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.listOp_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.wordSum_nil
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
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [ν.IsHaarMeasure] {J : Subgroup G}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem mem_dc {x y : G} :
    y ∈ (J : Set G) * {x} * (J : Set G) ↔ ∃ a ∈ J, ∃ b ∈ J, y = a * x * b := by
  constructor
  · rintro ⟨p, ⟨a, ha, q, hq, rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * x, ⟨a, ha, x, rfl, rfl⟩, b, hb, rfl⟩
private theorem dcF_apply (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G)) (x y : G) :
    dcF ν hJc hJo x y = ((J : Set G) * {x} * (J : Set G)).indicator (fun _ => (1 : ℂ)) y := rfl
private theorem dcF_mem (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G)) (x : G) :
    dcF ν hJc hJo x ∈ HeckeAlgebra.biInvariant ν J := by
  intro k hk y
  have hl : k * y ∈ (J : Set G) * {x} * (J : Set G) ↔ y ∈ (J : Set G) * {x} * (J : Set G) := by
    simp only [mem_dc]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by
        rw [mul_assoc, mul_assoc, ← mul_assoc a, ← h, inv_mul_cancel_left]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨k * a, mul_mem hk ha, b, hb, by simp only [mul_assoc]⟩
  have hr : y * k ∈ (J : Set G) * {x} * (J : Set G) ↔ y ∈ (J : Set G) * {x} * (J : Set G) := by
    simp only [mem_dc]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
        rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b * k, mul_mem hb hk, by simp only [mul_assoc]⟩
  have key : ∀ a b, (a ∈ (J : Set G) * {x} * (J : Set G) ↔ b ∈ (J : Set G) * {x} * (J : Set G)) →
      ((J : Set G) * {x} * (J : Set G)).indicator (fun _ => (1 : ℂ)) a =
        ((J : Set G) * {x} * (J : Set G)).indicator (fun _ => (1 : ℂ)) b := by
    intro a b h
    by_cases hb : b ∈ (J : Set G) * {x} * (J : Set G)
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (h.2 hb)]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun ha => hb (h.1 ha))]
  exact ⟨key _ _ hl, key _ _ hr⟩
private theorem act_eq_sum (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G)) (x : G)
    (S : Finset (G ⧸ J)) (hS : (S : Set (G ⧸ J)) = {c | ∃ k ∈ J, c = QuotientGroup.mk (k * x)})
    {v : V} (hv : v ∈ fixedVectors ρ J) :
    heckeAct ν ρ (dcF ν hJc hJo x) v = ((ν.real (J : Set G) : ℝ) : ℂ) • ∑ c ∈ S, ρ c.out v := by
  refine eq_of_forall_dual fun φ => ?_
  rw [dual_heckeAct ν (dcF ν hJc hJo x).mem (smooth_of_mem_fixedVectors hJo hv) φ]
  have hout : ∀ c ∈ S, c.out ∈ (J : Set G) * {x} * (J : Set G) := by
    intro c hc
    have hc' : c ∈ (S : Set (G ⧸ J)) := hc
    rw [hS] at hc'
    obtain ⟨k, hk, rfl⟩ := hc'
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (k * x)
    rw [mem_dc]
    exact ⟨k, hk, j, j.2, hj⟩
  have hfs : (finite_image_mk_of_isCompact (⟨J, hJo⟩ : OpenSubgroup G) (dc_compact hJc x)).toFinset = S := by
    refine Finset.coe_injective ?_
    rw [Set.Finite.coe_toFinset, hS]
    ext c
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_dc.1 hy
      exact ⟨a, ha, (QuotientGroup.mk_mul_of_mem _ hb)⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k * x, mem_dc.2 ⟨k, hk, 1, one_mem _, by simp⟩, rfl⟩
  have key := integral_eq_smul_sum_coset ν (⟨J, hJo⟩ : OpenSubgroup G) hJc (dc_compact hJc x)
    (f := fun g => dcF ν hJc hJo x g * φ (ρ g v))
    (fun y hy => by
      by_contra h
      exact hy (by rw [dcF_apply, Set.indicator_of_notMem h, zero_mul]))
    (fun g k hk => by
      have h1 := ((dcF_mem (ν := ν) hJc hJo x) k hk g).2
      have h2 : ρ k v = v := hv k hk
      simp only [h1, map_mul, Module.End.mul_apply, h2])
  rw [key, hfs, map_smul, map_sum, Complex.real_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [dcF_apply, Set.indicator_of_mem (hout c hc), one_mul]
private theorem comm_abstract (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G))
    (hcomm : ∀ a b : HeckeAlgebra.HeckeAlgebraLevel ν J hJc hJo, a * b = b * a)
    (Tx Ty : V → V) (x y : G) (Sx Sy : Finset (G ⧸ J))
    (hSx : (Sx : Set (G ⧸ J)) = {c | ∃ k ∈ J, c = QuotientGroup.mk (k * x)})
    (hSy : (Sy : Set (G ⧸ J)) = {c | ∃ k ∈ J, c = QuotientGroup.mk (k * y)})
    (hTx : ∀ v ∈ fixedVectors ρ J, Tx v = ∑ c ∈ Sx, ρ c.out v)
    (hTy : ∀ v ∈ fixedVectors ρ J, Ty v = ∑ c ∈ Sy, ρ c.out v)
    (hmx : ∀ v ∈ fixedVectors ρ J, Tx v ∈ fixedVectors ρ J)
    (hmy : ∀ v ∈ fixedVectors ρ J, Ty v ∈ fixedVectors ρ J)
    {v : V} (hv : v ∈ fixedVectors ρ J) : Tx (Ty v) = Ty (Tx v) := by
  have hc : ((ν.real (J : Set G) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (HeckeAlgebra.measureReal_compactOpen_pos ν hJc hJo).ne'
  have ax : ∀ u ∈ fixedVectors ρ J, heckeAct ν ρ (dcF ν hJc hJo x) u = ((ν.real (J : Set G) : ℝ) : ℂ) • Tx u :=
    fun u hu => by rw [act_eq_sum hJc hJo x Sx hSx hu, hTx u hu]
  have ay : ∀ u ∈ fixedVectors ρ J, heckeAct ν ρ (dcF ν hJc hJo y) u = ((ν.real (J : Set G) : ℝ) : ℂ) • Ty u :=
    fun u hu => by rw [act_eq_sum hJc hJo y Sy hSy hu, hTy u hu]
  have hs := smooth_of_mem_fixedVectors hJo hv
  have e1 : heckeAct ν ρ (dcF ν hJc hJo x) (heckeAct ν ρ (dcF ν hJc hJo y) v) =
      heckeAct ν ρ (dcF ν hJc hJo y) (heckeAct ν ρ (dcF ν hJc hJo x) v) := by
    have h := hcomm (HeckeAlgebra.HeckeAlgebraLevel.mk hJc hJo _ (dcF_mem hJc hJo x))
      (HeckeAlgebra.HeckeAlgebraLevel.mk hJc hJo _ (dcF_mem hJc hJo y))
    have h' := congrArg (HeckeAlgebra.HeckeAlgebraLevel.val hJc hJo) h
    have h'' : dcF ν hJc hJo x * dcF ν hJc hJo y = dcF ν hJc hJo y * dcF ν hJc hJo x := h'
    rw [← HeckeAlgebra.heckeAct_mul _ _ hs, ← HeckeAlgebra.heckeAct_mul _ _ hs, h'']
  rw [ay v hv, ax v hv, heckeAct_smul_right (dcF ν hJc hJo x).mem _ (smooth_of_mem_fixedVectors hJo (hmy v hv)),
    heckeAct_smul_right (dcF ν hJc hJo y).mem _ (smooth_of_mem_fixedVectors hJo (hmx v hv)),
    ax _ (hmy v hv), ay _ (hmx v hv)] at e1
  exact smul_right_injective V hc (smul_right_injective V hc e1)
end Abstract
section Concrete
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
private theorem mem_fixL_iff (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (v : LL μ) :
    v ∈ fixL μ w J ↔ v ∈ fixedVectors (locRep μ w) J := by
  have h := (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ (J.map (AdelicGLn.localEmbedding w))).2.1 v
  constructor
  · intro hv k hk
    exact (h.1 hv) _ (Subgroup.mem_map_of_mem _ hk)
  · intro hv
    refine h.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hv k hk
private theorem comm_same (x y : GL (Fin n) (w.adicCompletion K)) :
    Commute (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x)
      (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y) := by
  letI : MeasurableSpace (GL (Fin n) (w.adicCompletion K)) := borel _
  haveI : BorelSpace (GL (Fin n) (w.adicCompletion K)) := ⟨rfl⟩
  have hJc := GLnLocal.isCompact_integralGL (w.adicCompletion K) n
  have hJo := GLnLocal.isOpen_integralGL (w.adicCompletion K) n
  obtain ⟨fx, mx, px, sx, -, -⟩ := UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w _ x hJo hJc
  obtain ⟨fy, my, py, sy, -, -⟩ := UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w _ y hJo hJc
  have red : ∀ (z : GL (Fin n) (w.adicCompletion K))
      (f : {c : GL (Fin n) (w.adicCompletion K) ⧸ GLnLocal.integralGL (w.adicCompletion K) n |
        ∃ k ∈ GLnLocal.integralGL (w.adicCompletion K) n, c = QuotientGroup.mk (k * z)}.Finite)
      (s : ∀ (ι : Type) [Fintype ι] (y : ι → GL (Fin n) (w.adicCompletion K)),
        Function.Injective (fun i => (QuotientGroup.mk (y i) :
          GL (Fin n) (w.adicCompletion K) ⧸ GLnLocal.integralGL (w.adicCompletion K) n)) →
        Set.range (fun i => (QuotientGroup.mk (y i) :
          GL (Fin n) (w.adicCompletion K) ⧸ GLnLocal.integralGL (w.adicCompletion K) n)) =
          {c | ∃ k ∈ GLnLocal.integralGL (w.adicCompletion K) n, c = QuotientGroup.mk (k * z)} →
        ∀ v ∈ fixL μ w (GLnLocal.integralGL (w.adicCompletion K) n),
          Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) z v = ∑ i, rhoL μ w (y i) v),
      ∀ v ∈ fixedVectors (locRep μ w) (GLnLocal.integralGL (w.adicCompletion K) n),
        Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) z v =
          ∑ c ∈ f.toFinset, locRep μ w c.out v := by
    intro z f s v hv
    have := s (↥f.toFinset) (fun i => i.1.out)
      (fun a b h => Subtype.ext (by
        have h' : (QuotientGroup.mk a.1.out :
            GL (Fin n) (w.adicCompletion K) ⧸ GLnLocal.integralGL (w.adicCompletion K) n) =
            QuotientGroup.mk b.1.out := h
        rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h'))
      (by
        ext c
        constructor
        · rintro ⟨i, rfl⟩
          simpa [QuotientGroup.out_eq'] using (f.mem_toFinset.1 i.2)
        · intro hc
          exact ⟨⟨c, f.mem_toFinset.2 hc⟩, QuotientGroup.out_eq' c⟩)
      v ((mem_fixL_iff μ w _ v).2 hv)
    rw [this, ← Finset.sum_coe_sort f.toFinset]
    rfl
  have hcomm := GroundTheory.Automorphic.Spherical.heckeAlgebraLevel_mul_comm
    (F := w.adicCompletion K) (n := n) (μ := Measure.haar)
  have main := fun (p : LL μ) (hp : p ∈ fixedVectors (locRep μ w) (GLnLocal.integralGL (w.adicCompletion K) n)) =>
    comm_abstract (ν := Measure.haar) (ρ := locRep μ w) hJc hJo hcomm
      (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x)
      (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y) x y fx.toFinset fy.toFinset
      (by simp) (by simp) (red x fx sx) (red y fy sy)
      (fun v _ => (mem_fixL_iff μ w _ _).1 (mx v)) (fun v _ => (mem_fixL_iff μ w _ _).1 (my v)) hp
  refine ContinuousLinearMap.ext fun v => ?_
  have hp := (mem_fixL_iff μ w _ _).1
    ((UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ((GLnLocal.integralGL (w.adicCompletion K) n).map (AdelicGLn.localEmbedding w))).2.2.1 v)
  have ex : ∀ u, Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x u =
      Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x (prj (fixL μ w (GLnLocal.integralGL (w.adicCompletion K) n)) u) :=
    fun u => (congrArg (fun T => T u) px).symm
  have ey : ∀ u, Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y u =
      Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y (prj (fixL μ w (GLnLocal.integralGL (w.adicCompletion K) n)) u) :=
    fun u => (congrArg (fun T => T u) py).symm
  change Hop μ w _ x (Hop μ w _ y v) = Hop μ w _ y (Hop μ w _ x v)
  rw [ey v, ex v]
  exact main _ hp
private theorem rhoL_comm {w w' : Pl K} (h : w ≠ w') (g : GL (Fin n) (w.adicCompletion K))
    (g' : GL (Fin n) (w'.adicCompletion K)) : Commute (rhoL μ w g) (rhoL μ w' g') := by
  have hm := (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.1
  have hc := (UpperTheory.ConvolutionTheory.Tf.locEmb K n w).2.2.2.1 w' h.symm g g'
  change rhoF μ _ ∘L rhoF μ _ = rhoF μ _ ∘L rhoF μ _
  rw [← hm, ← hm]
  unfold rhoL at *
  rw [hc]
end Concrete
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w w' : Pl K),
      (∀ x y : GL (Fin n) (w.adicCompletion K), Commute (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x) (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y)) ∧
      (w ≠ w' → ∀ (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (x : GL (Fin n) (w.adicCompletion K)) (J' : Subgroup (GL (Fin n) (w'.adicCompletion K))) (x' : GL (Fin n) (w'.adicCompletion K)),
        IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) → IsOpen (J' : Set (GL (Fin n) (w'.adicCompletion K))) →
        IsCompact (J' : Set (GL (Fin n) (w'.adicCompletion K))) → Commute (Hop μ w J x) (Hop μ w' J' x')) ∧
      ∀ i i', Commute (Tsph μ w i) (Tsph μ w' i') := by
  intro K _ _ n μ _ w w'
  have hd : w ≠ w' → ∀ (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (x : GL (Fin n) (w.adicCompletion K)) (J' : Subgroup (GL (Fin n) (w'.adicCompletion K))) (x' : GL (Fin n) (w'.adicCompletion K)),
        IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) → IsOpen (J' : Set (GL (Fin n) (w'.adicCompletion K))) →
        IsCompact (J' : Set (GL (Fin n) (w'.adicCompletion K))) → Commute (Hop μ w J x) (Hop μ w' J' x') := by
    intro h J x J' x' hJo hJc hJo' hJc'
    have b := (UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w J x hJo hJc).2.2.2.2.1
    have b' := (UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w' J' x' hJo' hJc').2.2.2.2.1
    refine (b _ fun g => ?_).symm
    exact (b' _ fun g' => (rhoL_comm μ h g g')).symm
  refine ⟨comm_same μ w, hd, fun i i' => ?_⟩
  unfold Tsph
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  by_cases h : w = w'
  · subst h
    exact comm_same μ w _ _
  · exact hd h _ _ _ _ (GLnLocal.isOpen_integralGL _ n) (GLnLocal.isCompact_integralGL _ n)
      (GLnLocal.isOpen_integralGL _ n) (GLnLocal.isCompact_integralGL _ n)
end UpperTheory.ConvolutionTheory.Tf
