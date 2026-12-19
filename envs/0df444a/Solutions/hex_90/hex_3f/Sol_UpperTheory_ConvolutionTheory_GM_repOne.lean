-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.GM.repOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:12:00.613835+00:00
-- url     : https://prove2.me/submissions/36fb4c21-bd8f-402a-9b1b-5c0e6f2cad39

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_01.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ConvSpec
import Definitions.hex_1b.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFin
import Definitions.hex_8a.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwFin
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_40.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RrTens
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CompatEx
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_RepOne
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall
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
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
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
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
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
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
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
import Theorems.hex_c7.hex_e0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_add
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
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
import Theorems.hex_25.hex_a7.Thm_GroundTheory_Automorphic_Parabolic_diagPow_zero
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_18.hex_9a.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_compactSupportToL1
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_43.hex_db.Thm_GroundTheory_Automorphic_UnitaryRep_inner_integrated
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
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_d9.hex_5f.Thm_UpperTheory_ConvolutionTheory_GM_convSpec
import Theorems.hex_ab.hex_9e.Thm_UpperTheory_ConvolutionTheory_GM_heckeFin
import Theorems.hex_4f.hex_e6.Thm_UpperTheory_ConvolutionTheory_GM_sphEx
import Theorems.hex_58.hex_97.Thm_UpperTheory_ConvolutionTheory_GM_uiwFin
import Theorems.hex_78.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_commPrj
import Theorems.hex_66.hex_1f.Thm_UpperTheory_ConvolutionTheory_Tf_compatEx
import Theorems.hex_c1.hex_3d.Thm_UpperTheory_ConvolutionTheory_Tf_hopBasic
import Theorems.hex_6a.hex_62.Thm_UpperTheory_ConvolutionTheory_Tf_locEmb
import Theorems.hex_0d.hex_a8.Thm_UpperTheory_ConvolutionTheory_Tf_opAlg
import Theorems.hex_b8.hex_96.Thm_UpperTheory_ConvolutionTheory_Tf_rrTens
import Theorems.hex_28.hex_fd.Thm_UpperTheory_ConvolutionTheory_Tf_uiwPow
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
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
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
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
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


section
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped InnerProductSpace
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem cf_mul (w : Pl K) (x y : AdelicGLn.FiniteAdelicGL K n) : cf w (x * y) = cf w x * cf w y := by
  simp only [cf, map_mul, finAt_mul]
private theorem cf_loc (w : Pl K) (y : GL (Fin n) (w.adicCompletion K)) :
    cf w (AdelicGLn.localEmbedding (K := K) (n := n) w y) = y :=
  (UpperTheory.ConvolutionTheory.Tf.locEmb K n w).2.1 y
private theorem cf_loc_ne {w v : Pl K} (h : w ≠ v) (y : GL (Fin n) (v.adicCompletion K)) :
    cf w (AdelicGLn.localEmbedding (K := K) (n := n) v y) = 1 :=
  (UpperTheory.ConvolutionTheory.Tf.locEmb K n v).2.2.1 w h y
private theorem exists_sum (w : Pl K) (J : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (r : AdelicGLn.FiniteAdelicGL K n → ℂ) (hr : Free w r) (e₀ : TF K n)
    (h₀ : ∀ x, e₀ x = r x * (J : Set (GL (Fin n) (w.adicCompletion K))).indicator 1 (cf w x))
    (Q : Finset (GL (Fin n) (w.adicCompletion K) ⧸ J)) :
    ∃ e : TF K n, ∀ x, e x = r x * ∑ c ∈ Q,
      (J : Set (GL (Fin n) (w.adicCompletion K))).indicator (1 : GL (Fin n) (w.adicCompletion K) → ℂ) (c.out⁻¹ * cf w x) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨0, fun x => by simp⟩
  | insert c Q hc ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e + ltr (AdelicGLn.localEmbedding w c.out⁻¹) e₀, fun x => ?_⟩
    have h1 : ltr (AdelicGLn.localEmbedding w c.out⁻¹) e₀ x =
        r x * (J : Set (GL (Fin n) (w.adicCompletion K))).indicator (1 : GL (Fin n) (w.adicCompletion K) → ℂ) (c.out⁻¹ * cf w x) := by
      show e₀ (AdelicGLn.localEmbedding w c.out⁻¹ * x) = _
      rw [h₀, hr, cf_mul, cf_loc]
    rw [Finset.sum_insert hc, CompactlySupportedContinuousMap.add_apply, he, h1]
    ring
private theorem exists_mid (w : Pl K) (J : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (hJ : IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))))
    (S : Set (GL (Fin n) (w.adicCompletion K))) (hS : IsCompact S) (hSJ : ∀ g ∈ S, ∀ k ∈ J, g * k ∈ S)
    (r : AdelicGLn.FiniteAdelicGL K n → ℂ) (hr : Free w r) (e₀ : TF K n)
    (h₀ : ∀ x, e₀ x = r x * (J : Set (GL (Fin n) (w.adicCompletion K))).indicator 1 (cf w x)) :
    ∃ e : TF K n, ∀ x, e x = r x * S.indicator 1 (cf w x) := by
  classical
  haveI : DiscreteTopology (GL (Fin n) (w.adicCompletion K) ⧸ J) := QuotientGroup.discreteTopology hJ
  have hmk : Continuous (QuotientGroup.mk : GL (Fin n) (w.adicCompletion K) → GL (Fin n) (w.adicCompletion K) ⧸ J) :=
    continuous_quotient_mk'
  have hfin : ((QuotientGroup.mk : GL (Fin n) (w.adicCompletion K) → GL (Fin n) (w.adicCompletion K) ⧸ J) '' S).Finite :=
    (hS.image hmk).finite_of_discrete
  obtain ⟨e, he⟩ := exists_sum w J r hr e₀ h₀ hfin.toFinset
  refine ⟨e, fun x => ?_⟩
  rw [he]
  congr 1
  set g := cf w x
  have hcos : ∀ c : GL (Fin n) (w.adicCompletion K) ⧸ J, c.out⁻¹ * g ∈ J ↔ c = QuotientGroup.mk g := fun c => by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem hg, Finset.sum_eq_single (QuotientGroup.mk g)]
    · have hm : (QuotientGroup.mk g : GL (Fin n) (w.adicCompletion K) ⧸ J).out⁻¹ * g ∈ (J : Set (GL (Fin n) (w.adicCompletion K))) :=
        (hcos _).2 rfl
      rw [Set.indicator_of_mem hm]
      rfl
    · intro c _ hc
      exact Set.indicator_of_notMem (fun h => hc ((hcos c).1 h)) _
    · intro h
      exact absurd (hfin.mem_toFinset.2 ⟨g, hg, rfl⟩) h
  · rw [Set.indicator_of_notMem hg]
    refine Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (fun h => hg ?_) _
    obtain ⟨t, ht, rfl⟩ := hfin.mem_toFinset.1 hc
    have h2 := (hcos _).1 h
    have h3 : t⁻¹ * g ∈ J := QuotientGroup.eq.1 h2
    simpa using hSJ t ht _ h3
private theorem ofin_left (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure] (u : AdelicGLn.FiniteAdelicGL K n)
    (e : TF K n) (he : ∀ x, e (u * x) = e x) (v : LL μ) : rhoF μ u (Ofin μ m e v) = Ofin μ m e v := by
  have key : ∀ a b : LL μ, ⟪a, Ofin μ m e b⟫_ℂ = ∫ h, e h * ⟪a, rhoF μ h b⟫_ℂ ∂m := by
    intro a b
    unfold Ofin
    rw [UnitaryRep.inner_integrated]
    refine integral_congr_ae ((RightCosetSpace.coeFn_compactSupportToL1 m e).mono fun g hg => ?_)
    exact congrArg (· * _) hg
  refine ext_inner_left ℂ fun a => ?_
  have hadj : ⟪a, rhoF μ u (Ofin μ m e v)⟫_ℂ = ⟪rhoF μ u⁻¹ a, Ofin μ m e v⟫_ℂ := by
    rw [← (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.2.2.1 u, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj, key, key]
  have h1 : ∀ h, e h * ⟪rhoF μ u⁻¹ a, rhoF μ h v⟫_ℂ = (fun h => e h * ⟪a, rhoF μ h v⟫_ℂ) (u * h) := by
    intro h
    have : rhoF μ (u * h) v = rhoF μ u (rhoF μ h v) := by
      rw [(UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.1 u h]; rfl
    show _ = e (u * h) * _
    rw [he, this, ← (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.2.2.1 u, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [h1]
  exact integral_mul_left_eq_self (fun h => e h * ⟪a, rhoF μ h v⟫_ℂ) u
end SlopeTestRemainingChoices
section Aux2
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem iw_left (w : Pl K) (ν : Fin n → ℤ) {a : GL (Fin n) (w.adicCompletion K)}
    (ha : a ∈ GLnLocal.iwahori (w.adicCompletion K) n) (g : GL (Fin n) (w.adicCompletion K)) :
    a * g ∈ iwCoset w ν ↔ g ∈ iwCoset w ν := by
  constructor
  · rintro ⟨c, hc, b, hb, e⟩
    exact ⟨a⁻¹ * c, mul_mem (inv_mem ha) hc, b, hb, by
      simp only [mul_assoc] at e ⊢
      rw [← e, inv_mul_cancel_left]⟩
  · rintro ⟨c, hc, b, hb, rfl⟩
    exact ⟨a * c, mul_mem ha hc, b, hb, by simp only [mul_assoc]⟩
private theorem iw_ind (w : Pl K) (ν : Fin n → ℤ) {a : GL (Fin n) (w.adicCompletion K)}
    (ha : a ∈ GLnLocal.iwahori (w.adicCompletion K) n) (g : GL (Fin n) (w.adicCompletion K)) :
    (iwCoset w ν).indicator (1 : GL (Fin n) (w.adicCompletion K) → ℂ) (a * g) =
      (iwCoset w ν).indicator (1 : GL (Fin n) (w.adicCompletion K) → ℂ) g := by
  classical
  simp only [Set.indicator_apply, iw_left w ν ha g, Pi.one_apply]
private theorem iw_right (w : Pl K) (ν : Fin n → ℤ) {g k : GL (Fin n) (w.adicCompletion K)}
    (hg : g ∈ iwCoset w ν) (hk : k ∈ GLnLocal.iwahori (w.adicCompletion K) n) : g * k ∈ iwCoset w ν := by
  obtain ⟨c, hc, b, hb, rfl⟩ := hg
  exact ⟨c, hc, b * k, mul_mem hb hk, by simp only [mul_assoc]⟩
private theorem iw_compact (w : Pl K) (ν : Fin n → ℤ)
    (hI : IsCompact (GLnLocal.iwahori (w.adicCompletion K) n : Set (GL (Fin n) (w.adicCompletion K)))) :
    IsCompact (iwCoset w ν) := by
  have e : iwCoset w ν = (fun q : GL (Fin n) (w.adicCompletion K) × GL (Fin n) (w.adicCompletion K) =>
      q.1 * Cartan.diagPow (w.adicCompletion K) n ν * q.2) ''
      ((GLnLocal.iwahori (w.adicCompletion K) n : Set (GL (Fin n) (w.adicCompletion K))) ×ˢ
        (GLnLocal.iwahori (w.adicCompletion K) n : Set (GL (Fin n) (w.adicCompletion K)))) := by
    ext g
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [e]
  exact (hI.prod hI).image ((continuous_fst.mul continuous_const).mul continuous_snd)
private theorem iw_zero (w : Pl K) :
    iwCoset w (0 : Fin n → ℤ) = (GLnLocal.iwahori (w.adicCompletion K) n : Set (GL (Fin n) (w.adicCompletion K))) := by
  ext g
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [GroundTheory.Automorphic.Parabolic.diagPow_zero, mul_one]
    exact mul_mem ha hb
  · intro hg
    exact ⟨g, hg, 1, one_mem _, by rw [GroundTheory.Automorphic.Parabolic.diagPow_zero, mul_one, mul_one]⟩
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
private theorem comm_hop (B : LL μ →L[ℂ] LL μ) (hB : ∀ h, Commute B (rhoF μ h)) (w : Pl K)
    (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (x : GL (Fin n) (w.adicCompletion K))
    (ho : IsOpen (J : Set (GL (Fin n) (w.adicCompletion K)))) (hc : IsCompact (J : Set (GL (Fin n) (w.adicCompletion K)))) :
    Commute B (Hop μ w J x) :=
  (UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w J x ho hc).2.2.2.2.1 B fun g => hB _
private theorem comm_ev (𝔞 : Amp μ) {ev : PR K n →+* (LL μ →L[ℂ] LL μ)} (hev : 𝔞.IsEv ev)
    (B : LL μ →L[ℂ] LL μ) (hB : ∀ h, Commute B (rhoF μ h)) {w : Pl K} (hw : w ∉ 𝔞.S)
    (q : MvPolynomial (Fin n) ℂ) : Commute B (ev (map C (atPl w q))) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [atPl, rename_C, map_C]
    rw [hev.const a]
    exact (Commute.one_right B).smul_right a
  | add p q hp hq =>
    simp only [atPl, map_add] at hp hq ⊢
    exact hp.add_right hq
  | mul_X p i hp =>
    simp only [atPl, map_mul, rename_X, map_X] at hp ⊢
    refine hp.mul_right ?_
    rw [hev.hecke w hw i]
    exact (comm_hop B hB w _ _ (GLnLocal.isOpen_integralGL _ n) (GLnLocal.isCompact_integralGL _ n)).smul_right _
end Aux2
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace UpperTheory.ConvolutionTheory.GM
theorem _root_.solution :
    RepOne := by
  intro K _ _ _ n hn μ _ 𝔞 ev hev w₀ hw₀ ν hν T hT p h hsph r hr₀ hrT hU j wd e₀ e₁ h₀ h₁
  classical
  obtain ⟨m, hm, hC⟩ := (UpperTheory.ConvolutionTheory.Tf.compatEx K n hn).2.1 μ 𝔞.ν
  haveI := hm
  have hne : ∀ w ∈ T, w ≠ w₀ := fun w hw e => hT w hw (e ▸ hw₀)
  have hI := UpperTheory.ConvolutionTheory.Tf.uiwPow K n μ w₀ ν ν hν hν
  have hIo := hI.2.2.1
  have hIc := hI.2.2.2.1

  have hcf : ∀ w ∈ T, ∀ (y : GL (Fin n) (w₀.adicCompletion K)) (x : AdelicGLn.FiniteAdelicGL K n),
      cf w (AdelicGLn.localEmbedding w₀ y * x) = cf w x := fun w hw y x => by
    rw [cf_mul, cf_loc_ne (hne w hw), one_mul]
  have hcf' : ∀ w ∈ T, ∀ (y : GL (Fin n) (w.adicCompletion K)) (x : AdelicGLn.FiniteAdelicGL K n),
      cf w₀ (AdelicGLn.localEmbedding w y * x) = cf w₀ x := fun w hw y x => by
    rw [cf_mul, cf_loc_ne (hne w hw).symm, one_mul]
  set ind : AdelicGLn.FiniteAdelicGL K n → ℂ := fun x =>
    ∏ w ∈ T, (GLnLocal.integralGL (w.adicCompletion K) n : Set _).indicator 1 (cf w x) with hind
  have hindF : Free w₀ ind := fun y x =>
    Finset.prod_congr rfl fun w hw => by rw [hcf w hw]
  have hfree : Free w₀ (fun x => r x * ind x) := fun y x => by
    show r _ * ind _ = _
    rw [hr₀ y x, hindF y x]

  obtain ⟨e', he'⟩ := exists_mid w₀ (GLnLocal.iwahori (w₀.adicCompletion K) n) hIo
    (iwCoset w₀ fun i => (j : ℤ) * ν i) (iw_compact w₀ _ hIc) (fun g hg k hk => iw_right w₀ _ hg hk)
    (fun x => r x * ind x) hfree e₀ (fun x => by rw [h₀, iw_zero]; ring)
  have hH := UpperTheory.ConvolutionTheory.GM.heckeFin K n hn μ m 𝔞 ev hev T hT p h hsph
    (fun x => r x * (iwCoset w₀ fun i => (j : ℤ) * ν i).indicator 1 (cf w₀ x))
    (fun w hw y x => by
      show r _ * _ = r _ * _
      rw [hrT w hw y x, hcf' w hw]) e' e₁ (fun x => by rw [he']; ring) h₁
  have hUf := UpperTheory.ConvolutionTheory.GM.uiwFin K n hn μ m w₀ ν hν j (fun x => r x * ind x) hfree e₀ e'
    (fun x => by rw [h₀]; ring) he'

  have cp := UpperTheory.ConvolutionTheory.Tf.commPrj K n μ 𝔞.U
  have hinv : ∀ u ∈ 𝔞.U, ∀ x, e₁ (u * x) = e₁ x := fun u hu x => by
    obtain ⟨hu₁, hu₂⟩ := hU u hu
    have hint : ∀ w, cf w u ∈ GLnLocal.integralGL (w.adicCompletion K) n :=
      (AdelicGLn.mem_integralFiniteGL_iff_forall K n).1 (𝔞.le hu)
    rw [h₁, h₁, hu₂, cf_mul]
    congr 1
    · congr 1
      exact iw_ind w₀ _ hu₁ _
    · refine Finset.prod_congr rfl fun w hw => ?_
      rw [cf_mul]
      exact (((UpperTheory.ConvolutionTheory.GM.sphEx K n hn w).2.2 (p w) (h w) (hsph w hw)).2.2 _ (hint w) _).1
  have hP : prj (fixF μ 𝔞.U) * Ofin μ m e₁ = Ofin μ m e₁ :=
    ContinuousLinearMap.ext fun v => cp.2.2.2.1 _
      ((cp.2.1 _).2 fun u hu => ofin_left μ m u e₁ (hinv u hu) v)
  have hR := fun β : TI K n => (UpperTheory.ConvolutionTheory.Tf.opAlg K n μ 𝔞.ν m).2.2.2.2.2.2.2.2 β
  have hOP : ∀ β : TI K n, Commute (Oinf μ 𝔞.ν β) (prj (fixF μ 𝔞.U)) := fun β =>
    cp.2.2.2.2.2.2.2.2 _ fun u _ => hR β u
  have hconv : ∀ β γ : TI K n, Oinf μ 𝔞.ν (GM.conv 𝔞.ν β γ) = Oinf μ 𝔞.ν β * Oinf μ 𝔞.ν γ := fun β γ =>
    (UpperTheory.ConvolutionTheory.GM.convSpec K n hn 𝔞.ν β γ).2 μ
  have hlet : ∀ x, ev (C (X x)) = Oinf μ 𝔞.ν (letter 𝔞.a₀ x) * prj (fixF μ 𝔞.U) := by
    rintro (_ | x)
    · exact hev.amp
    · exact hev.cen x
  have hW : ∀ wd : List (Option (Ix K n)), Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ wd) * Ofin μ m e₁ =
      ev (C (mono wd)) * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₁) := by
    intro wd
    induction wd with
    | nil => simp [word, mono]
    | cons x w ih =>
      have hm1 : mono (x :: w) = X x * mono w := by simp [mono]
      calc Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ (x :: w)) * Ofin μ m e₁
          = Oinf μ 𝔞.ν (letter 𝔞.a₀ x) * (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ w) * (prj (fixF μ 𝔞.U) * Ofin μ m e₁)) := by
            rw [hP, word, hconv, mul_assoc]
        _ = ev (C (X x)) * (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ w) * Ofin μ m e₁) := by
            rw [hlet, ← mul_assoc (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ w)), (hOP _).eq]
            simp only [mul_assoc]
        _ = ev (C (mono (x :: w))) * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₁) := by
            rw [ih, hm1, C_mul, map_mul, mul_assoc]
  have hEv : Commute (Oinf μ 𝔞.ν 𝔞.a₀) (ev (map C (∏ w ∈ T, atPl w (p w)))) := by
    refine Finset.prod_induction _ (fun q => Commute (Oinf μ 𝔞.ν 𝔞.a₀) (ev (map C q))) ?_ ?_ ?_
    · intro a b ha hb
      rw [map_mul, map_mul]
      exact ha.mul_right hb
    · rw [map_one, map_one]
      exact Commute.one_right _
    · exact fun w hw => comm_ev 𝔞 hev _ (hR _) (hT w hw) _
  have hUj : Commute (Oinf μ 𝔞.ν 𝔞.a₀) (Uiw μ w₀ ν ^ j) :=
    (comm_hop _ (hR _) w₀ _ _ hIo hIc).pow_right j
  have hrr := fun β : TI K n => fun e : TF K n => UpperTheory.ConvolutionTheory.Tf.rrTens K n hn μ 𝔞.ν m hC β e
  rw [hrr, hrr]
  show Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ (none :: wd)) * Ofin μ m e₁ =
    𝔞.A * ((ev (C (mono wd) * map C (∏ w ∈ T, atPl w (p w))) * Uiw μ w₀ ν ^ j) * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₀))
  have hB : Ofin μ m e₁ = ev (map C (∏ w ∈ T, atPl w (p w))) * (Uiw μ w₀ ν ^ j * Ofin μ m e₀) := by
    rw [hH, hUf]; rfl
  have hA : 𝔞.A = Oinf μ 𝔞.ν 𝔞.a₀ * prj (fixF μ 𝔞.U) := rfl
  calc Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ (none :: wd)) * Ofin μ m e₁
      = Oinf μ 𝔞.ν 𝔞.a₀ * (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ wd) * (prj (fixF μ 𝔞.U) * Ofin μ m e₁)) := by
        rw [hP, word, hconv, mul_assoc]; rfl
    _ = 𝔞.A * (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ wd) * Ofin μ m e₁) := by
        rw [hA, ← mul_assoc (Oinf μ 𝔞.ν (word 𝔞.ν 𝔞.a₀ wd)), (hOP _).eq]
        simp only [mul_assoc]
    _ = 𝔞.A * (ev (C (mono wd)) * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₁)) := by rw [hW]
    _ = 𝔞.A * (ev (C (mono wd)) * (ev (map C (∏ w ∈ T, atPl w (p w))) * (Uiw μ w₀ ν ^ j * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₀)))) := by
        rw [hB, ← mul_assoc (Oinf μ 𝔞.ν 𝔞.a₀), hEv.eq, mul_assoc, ← mul_assoc (Oinf μ 𝔞.ν 𝔞.a₀), hUj.eq, mul_assoc]
    _ = 𝔞.A * ((ev (C (mono wd) * map C (∏ w ∈ T, atPl w (p w))) * Uiw μ w₀ ν ^ j) * (Oinf μ 𝔞.ν 𝔞.a₀ * Ofin μ m e₀)) := by
        rw [map_mul]
        simp only [mul_assoc]
end UpperTheory.ConvolutionTheory.GM
