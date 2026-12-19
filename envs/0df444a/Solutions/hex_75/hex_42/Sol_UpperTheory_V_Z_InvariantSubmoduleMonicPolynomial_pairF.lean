-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.pairF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:39:00.097499+00:00
-- url     : https://prove2.me/submissions/e05a792d-ad09-4ff6-a981-bc7b0fdf246f

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_cc.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_Master
import Definitions.hex_b1.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SwapInt
import Definitions.hex_1d.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_ThBasic
import Definitions.hex_65.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BfFun
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_AdMeas
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_96.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LongCell
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_cb.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_ContLv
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
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_e1.hex_c8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_unipOne_zero
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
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
import Theorems.hex_06.hex_82.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_secondCountableTopology
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_42.hex_f0.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_pos_lt_top
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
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
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
import Theorems.hex_3f.hex_6d.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_adMeas
import Theorems.hex_90.hex_b3.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_bfFun
import Theorems.hex_15.hex_8a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_blkLaws
import Theorems.hex_77.hex_16.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_hpSpec
import Theorems.hex_4a.hex_d8.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_longCell
import Theorems.hex_de.hex_de.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_master
import Theorems.hex_46.hex_78.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_thBasic
import Theorems.hex_4d.hex_d2.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_thCt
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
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
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
private theorem five {M₁ M₂ T Kc U : Type} [MeasurableSpace M₁] [MeasurableSpace M₂] [MeasurableSpace T] [MeasurableSpace Kc]
    [MeasurableSpace U] (a₁ : Measure M₁) (a₂ : Measure M₂) (τ : Measure T) (κ : Measure Kc) (ν : Measure U)
    [SFinite a₁] [SFinite a₂] [SFinite τ] [SFinite κ] [SFinite ν] (G : M₁ × M₂ × T × Kc × U → ℂ)
    (h : Integrable G (a₁.prod (a₂.prod (τ.prod (κ.prod ν))))) :
    ∫ p, G p ∂(a₁.prod (a₂.prod (τ.prod (κ.prod ν)))) =
      ∫ m₁, ∫ m₂, ∫ t, ∫ k, ∫ X, G (m₁, m₂, t, k, X) ∂ν ∂κ ∂τ ∂a₂ ∂a₁ := by
  rw [integral_prod _ h]
  refine integral_congr_ae ?_
  filter_upwards [h.prod_right_ae] with m₁ h1
  rw [integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae] with m₂ h2
  rw [integral_prod _ h2]
  refine integral_congr_ae ?_
  filter_upwards [h2.prod_right_ae] with t h3
  rw [integral_prod _ h3]
private theorem swap {M Z : Type} [MeasurableSpace M] [MeasurableSpace Z] (a : Measure M) (ζ : Measure Z) [IsFiniteMeasure a]
    [SFinite ζ] (u : Z → ℂ) (hu : Integrable u ζ) (b : M → M → Z → ℂ)
    (hb : StronglyMeasurable fun p : (M × M) × Z => b p.1.1 p.1.2 p.2) (C : ℝ) (hC : ∀ x y z, ‖b x y z‖ ≤ C) :
    (∀ x y, Integrable (fun z => u z * b x y z) ζ) ∧
    Integrable (fun m : M × M => ∫ z, u z * b m.1 m.2 z ∂ζ) (a.prod a) ∧
    Integrable (fun z => u z * ∫ x, ∫ y, b x y z ∂a ∂a) ζ ∧
    ∫ m : M × M, ∫ z, u z * b m.1 m.2 z ∂ζ ∂(a.prod a) = ∫ z, u z * ∫ x, ∫ y, b x y z ∂a ∂a ∂ζ := by
  have h0 : Integrable (fun p : (M × M) × Z => u p.2 * b p.1.1 p.1.2 p.2) ((a.prod a).prod ζ) :=
    (hu.comp_snd (a.prod a)).mul_bdd hb.aestronglyMeasurable (Eventually.of_forall fun p => hC _ _ _)
  have h1 : ∀ z, ∫ m : M × M, u z * b m.1 m.2 z ∂(a.prod a) = u z * ∫ x, ∫ y, b x y z ∂a ∂a := by
    intro z
    rw [integral_const_mul, integral_prod]
    exact Integrable.of_bound (hb.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _ _ _)
  refine ⟨fun x y => ?_, h0.integral_prod_left, ?_, ?_⟩
  · exact hu.mul_bdd (hb.comp_measurable (g := fun z => ((x, y), z)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _ _ _)
  · simpa only [h1] using h0.integral_prod_right
  · rw [integral_integral_swap (f := fun (m : M × M) z => u z * b m.1 m.2 z) h0]
    simp only [h1]
private theorem two {M T Kc U : Type} [MeasurableSpace M] [MeasurableSpace T] [MeasurableSpace Kc]
    [MeasurableSpace U] (a : Measure M) (τ : Measure T) (κ : Measure Kc) (ν : Measure U)
    [IsFiniteMeasure a] [SFinite τ] [SFinite κ] [SFinite ν]
    (u : T × Kc → ℂ) (hu : Integrable u (τ.prod κ)) (b : M → M → T × Kc → ℂ)
    (hb : StronglyMeasurable fun p : (M × M) × T × Kc => b p.1.1 p.1.2 p.2) (C : ℝ) (hC : ∀ x y z, ‖b x y z‖ ≤ C)
    (u' : (T × Kc) × U → ℂ) (hu' : Integrable u' ((τ.prod κ).prod ν)) (b' : M → M → (T × Kc) × U → ℂ)
    (hb' : StronglyMeasurable fun p : (M × M) × (T × Kc) × U => b' p.1.1 p.1.2 p.2) (C' : ℝ) (hC' : ∀ x y z, ‖b' x y z‖ ≤ C') :
    ∫ x, ∫ y, ∫ t, ∫ k, (u (t, k) * b x y (t, k) + ∫ X, u' ((t, k), X) * b' x y ((t, k), X) ∂ν) ∂κ ∂τ ∂a ∂a =
      ∫ t, ∫ k, u (t, k) * ∫ x, ∫ y, b x y (t, k) ∂a ∂a ∂κ ∂τ +
        ∫ t, ∫ k, ∫ X, u' ((t, k), X) * ∫ x, ∫ y, b' x y ((t, k), X) ∂a ∂a ∂ν ∂κ ∂τ := by
  obtain ⟨p1, p2, p3, p4⟩ := swap a _ u hu b hb C hC
  obtain ⟨q1, q2, q3, q4⟩ := swap a _ u' hu' b' hb' C' hC'
  have h1 : ∀ x y, ∫ t, ∫ k, (u (t, k) * b x y (t, k) + ∫ X, u' ((t, k), X) * b' x y ((t, k), X) ∂ν) ∂κ ∂τ =
      ∫ z, u z * b x y z ∂(τ.prod κ) + ∫ z, u' z * b' x y z ∂((τ.prod κ).prod ν) := by
    intro x y
    rw [integral_prod _ (q1 x y), ← integral_add (p1 x y) (q1 x y).integral_prod_left]
    exact (integral_prod _ ((p1 x y).add (q1 x y).integral_prod_left)).symm
  simp only [h1]
  refine (integral_prod (fun m : M × M => ∫ z, u z * b m.1 m.2 z ∂(τ.prod κ) +
    ∫ z, u' z * b' m.1 m.2 z ∂((τ.prod κ).prod ν)) (p2.add q2)).symm.trans ?_
  rw [integral_add p2 q2, p4, q4, integral_prod _ p3, integral_prod _ q3,
    integral_prod _ q3.integral_prod_left]
private theorem twoC {M Kc U : Type} [MeasurableSpace M] [MeasurableSpace Kc] [MeasurableSpace U]
    [TopologicalSpace M] [TopologicalSpace Kc] [TopologicalSpace U] [BorelSpace M] [BorelSpace Kc] [BorelSpace U]
    [SecondCountableTopology M] [SecondCountableTopology Kc] [SecondCountableTopology U]
    (a : Measure M) (κ : Measure Kc) (ν : Measure U)
    [IsFiniteMeasure a] [IsFiniteMeasure κ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (u : ℝ → ℂ) (hu : Continuous u) (hus : HasCompactSupport u) (b : M → M → Kc → ℂ)
    (hb : Continuous fun p : (M × M) × Kc => b p.1.1 p.1.2 p.2) (C : ℝ) (hC : ∀ x y z, ‖b x y z‖ ≤ C)
    (u' : ℝ → Kc → U → ℂ) (hu' : Continuous fun p : (ℝ × Kc) × U => u' p.1.1 p.1.2 p.2)
    (hus' : HasCompactSupport fun p : (ℝ × Kc) × U => u' p.1.1 p.1.2 p.2) (b' : M → M → Kc → U → ℂ)
    (hb' : Continuous fun p : (M × M) × Kc × U => b' p.1.1 p.1.2 p.2.1 p.2.2) (C' : ℝ) (hC' : ∀ x y k X, ‖b' x y k X‖ ≤ C') :
    ∫ x, ∫ y, ∫ t, ∫ k, (u t * b x y k + ∫ X, u' t k X * b' x y k X ∂ν) ∂κ ∂volume ∂a ∂a =
      (∫ t, u t) * ∫ k, ∫ x, ∫ y, b x y k ∂a ∂a ∂κ +
        ∫ t, ∫ k, ∫ X, u' t k X * ∫ x, ∫ y, b' x y k X ∂a ∂a ∂ν ∂κ := by
  have h := two a volume κ ν (fun p => u p.1) ((hu.integrable_of_hasCompactSupport hus).comp_fst κ)
    (fun x y p => b x y p.2) (hb.comp (continuous_fst.prodMk continuous_snd.snd)).stronglyMeasurable C (fun _ _ _ => hC _ _ _)
    (fun p => u' p.1.1 p.1.2 p.2) (hu'.integrable_of_hasCompactSupport hus') (fun x y p => b' x y p.1.2 p.2)
    (hb'.comp (continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.snd))).stronglyMeasurable C'
    (fun _ _ _ => hC' _ _ _ _)
  refine h.trans ?_
  simp only [integral_const_mul, integral_mul_const]
private theorem bf_lv {K : Type} [Field K] [NumberField K] {f : G1 K (2 + 2) → ℂ} (hf : SFun f) (β : ℝ → ℂ) (x y : G1 K 2) (t : ℝ)
    (g : G1 K (2 + 2)) :
    bf β f (lv x y t * g) = β (t + HH g) * Complex.exp (2 * ((t : ℂ) + (HH g : ℂ))) * f (lv x y 0 * g) := by
  have h1 : HP 2 2 (lv x y t * g) = t + HH g := by
    have := (hpSpec (K := K)).1 0 x y t g
    rwa [show nn (0 : UPos (2 + 2) 2 → 𝔸[K]) = 1 from unipOne_zero 2, one_mul] at this
  have h2 : f (lv x y t * g) = f (lv x y 0 * g) := by
    rw [← hf.ray t (lv x y 0 * g), ← mul_assoc, (blkLaws (K := K)).2.1, one_mul, one_mul, add_zero]
  rw [bf, h1, h2]
  congr 3
  push_cast
  ring
private theorem inner_eq {K : Type} [Field K] [NumberField K] {f f' : G1 K (2 + 2) → ℂ} {β β' : ℝ → ℂ} (hf : SFun f) (hf' : SFun f')
    (hβ' : Continuous β') (hβs' : HasCompactSupport β') (x y : G1 K 2) (t : ℝ) (k : G1 K (2 + 2)) (hk : k ∈ KG K (2 + 2)) :
    (Real.exp (-4 * t) : ℂ) * ∫ X in unipFundamentalDomain K (2 + 2) 2,
      conj (bf β f (nn X * lv x y t * k)) * th (bf β' f') (nn X * lv x y t * k) ∂unipMeasure K (2 + 2) 2 =
    (volN K * (conj (β t) * β' t)) * (conj (f (lv x y 0 * k)) * f' (lv x y 0 * k)) +
      ∫ X, (conj (β t) * β' (HH (w0 K * nn X * k) - t) * Complex.exp (2 * (HH (w0 K * nn X * k) : ℂ))) *
        (conj (f (lv x y 0 * k)) * f' (lv y x 0 * (w0 K * nn X * k))) ∂unipMeasure K (2 + 2) 2 := by
  obtain ⟨hP', hB', -⟩ := bfFun f' β' hf' hβ' hβs'
  have hH : HH k = 0 := ((hpSpec (K := K)).2.1 k hk).1
  have h1 : ∀ X, bf β f (nn X * lv x y t * k) = β t * Complex.exp (2 * (t : ℂ)) * f (lv x y 0 * k) := by
    intro X
    have h : bf β f (nn X * lv x y t * k) = bf β f (lv x y t * k) := by
      have h0 : HP 2 2 (nn X * lv x y t * k) = HP 2 2 (lv x y t * k) := by
        have := (hpSpec (K := K)).1 X 1 1 0 (lv x y t * k)
        rwa [(blkLaws (K := K)).2.2.1, mul_one, zero_add, ← mul_assoc] at this
      rw [bf, bf, h0, mul_assoc (nn X), hf.unip]
    rw [h, bf_lv hf, hH]
    simp
  obtain ⟨e, he, hm⟩ := adMeas x y t
  have h2 : ∫ X, bf β' f' (w0 K * nn X * (lv x y t * k)) ∂unipMeasure K (2 + 2) 2 =
      (Real.exp (4 * t) : ℂ) * ∫ X, bf β' f' (lv y x (-t) * (w0 K * nn X * k)) ∂unipMeasure K (2 + 2) 2 := by
    have h3 := integral_map_equiv (μ := unipMeasure K (2 + 2) 2) e.toHomeomorph.toMeasurableEquiv
      (fun X => bf β' f' (lv y x (-t) * (w0 K * nn X * k)))
    have h4 : (e.toHomeomorph.toMeasurableEquiv : _ → _) = e := rfl
    rw [h4, hm, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul] at h3
    rw [h3]
    refine integral_congr_ae (Eventually.of_forall fun X => congrArg (bf β' f') ?_)
    show w0 K * nn X * (lv x y t * k) = lv y x (-t) * (w0 K * nn (e X) * k)
    rw [← mul_assoc, mul_assoc (w0 K), he, ← mul_assoc, (blkLaws (K := K)).2.2.2.2.2.2.2.2.2.1]
    simp only [mul_assoc]
  simp only [h1]
  simp only [mul_assoc (nn _)]
  rw [integral_const_mul, (thCt _ hP' hB' (lv x y t * k)).2.2.2, h2, bf_lv hf', hH]
  simp only [bf_lv hf']
  have hc : conj (Complex.exp (2 * (t : ℂ))) = Complex.exp (2 * (t : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_ofNat]
  have e1 : (Real.exp (-4 * t) : ℂ) * Complex.exp (2 * (t : ℂ)) * Complex.exp (2 * (t : ℂ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  have e2 : ∀ s : ℝ, (Real.exp (-4 * t) : ℂ) * Complex.exp (2 * (t : ℂ)) * (Real.exp (4 * t) : ℂ) *
      Complex.exp (2 * (((-t : ℝ) : ℂ) + s)) = Complex.exp (2 * (s : ℂ)) := by
    intro s
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [mul_add, mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  simp only [map_mul, hc, add_zero, Complex.ofReal_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · linear_combination (volN K * (conj (β t) * β' t)) * (conj (f (lv x y 0 * k)) * f' (lv x y 0 * k)) * e1
  · refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [neg_add_eq_sub, ← e2 (HH (w0 K * nn X * k))]
    ring
private theorem cont_lv {K : Type} [Field K] [NumberField K] : Continuous fun p : G1 K 2 × G1 K 2 => lv p.1 p.2 0 :=
  (blkLaws (K := K)).2.2.2.1.comp (f := fun p : G1 K 2 × G1 K 2 => (p.1, p.2, (0 : ℝ)))
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
private theorem cont_w {K : Type} [Field K] [NumberField K] :
    Continuous fun p : KG K (2 + 2) × (UPos (2 + 2) 2 → 𝔸[K]) => w0 K * nn p.2 * p.1.1 :=
  (continuous_const.mul ((continuous_unipOne 2).comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)
private theorem cont_b {K Z : Type} [Field K] [NumberField K] [TopologicalSpace Z] {f f' : G1 K (2 + 2) → ℂ} (hf : Continuous f)
    (hf' : Continuous f') {i j : Z → G1 K (2 + 2)} (hi : Continuous i) (hj : Continuous j) :
    Continuous (fun p : (G1 K 2 × G1 K 2) × Z => conj (f (lv p.1.1 p.1.2 0 * i p.2)) * f' (lv p.1.1 p.1.2 0 * j p.2)) ∧
    Continuous fun p : (G1 K 2 × G1 K 2) × Z => conj (f (lv p.1.1 p.1.2 0 * i p.2)) * f' (lv p.1.2 p.1.1 0 * j p.2) := by
  have h1 : Continuous fun p : (G1 K 2 × G1 K 2) × Z => lv p.1.1 p.1.2 0 := cont_lv.comp continuous_fst
  have h2 : Continuous fun p : (G1 K 2 × G1 K 2) × Z => lv p.1.2 p.1.1 0 :=
    cont_lv.comp (f := fun p : (G1 K 2 × G1 K 2) × Z => (p.1.2, p.1.1)) (continuous_fst.snd.prodMk continuous_fst.fst)
  have h3 := Complex.continuous_conj.comp' (hf.comp' (h1.mul (hi.comp' continuous_snd)))
  exact ⟨h3.mul (hf'.comp' (h1.mul (hj.comp' continuous_snd))), h3.mul (hf'.comp' (h2.mul (hj.comp' continuous_snd)))⟩
private theorem cont_u {Z U : Type} [TopologicalSpace Z] [TopologicalSpace U] [T2Space Z] [T2Space U] [CompactSpace Z]
    {β β' : ℝ → ℂ} (hβ : Continuous β) (hβs : HasCompactSupport β) (hβ' : Continuous β') (hβs' : HasCompactSupport β')
    (h : Z → U → ℝ) (hh : Continuous fun p : Z × U => h p.1 p.2)
    (hS : ∀ R : ℝ, ∃ S : Set U, IsCompact S ∧ ∀ X k, -R ≤ h k X → X ∈ S) :
    Continuous (fun p : (ℝ × Z) × U => conj (β p.1.1) * β' (h p.1.2 p.2 - p.1.1) * Complex.exp (2 * (h p.1.2 p.2 : ℂ))) ∧
    HasCompactSupport fun p : (ℝ × Z) × U => conj (β p.1.1) * β' (h p.1.2 p.2 - p.1.1) * Complex.exp (2 * (h p.1.2 p.2 : ℂ)) := by
  have hH : Continuous fun p : (ℝ × Z) × U => h p.1.2 p.2 := hh.comp (continuous_fst.snd.prodMk continuous_snd)
  have ht : Continuous fun p : (ℝ × Z) × U => p.1.1 := continuous_fst.fst
  refine ⟨((Complex.continuous_conj.comp (hβ.comp ht)).mul (hβ'.comp (hH.sub ht))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hH))), ?_⟩
  obtain ⟨R, hR⟩ := hβs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := hβs'.isCompact.isBounded.subset_closedBall 0
  obtain ⟨S, hS, hS'⟩ := hS (R + R')
  refine HasCompactSupport.intro ((hβs.isCompact.prod isCompact_univ).prod hS) fun p hp => ?_
  by_contra h0
  have h1 : p.1.1 ∈ tsupport β := subset_tsupport _ fun h1 => h0 (by simp only [h1, map_zero, zero_mul])
  have h2 : h p.1.2 p.2 - p.1.1 ∈ tsupport β' := subset_tsupport _ fun h1 => h0 (by simp only [h1, mul_zero, zero_mul])
  have h3 := hR h1
  have h4 := hR' h2
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h3 h4
  exact hp ⟨⟨h1, mem_univ _⟩, hS' _ _ (by linarith [h3.1, h4.1])⟩
end

set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    ∀ {K : Type} [Field K] [NumberField K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2)) [μ₂.IsHaarMeasure] (κ : Measure (KG K (2 + 2))) [κ.IsHaarMeasure] (c : ℝ), Unf μ μ₂ κ c → ∀ (f f' : G1 K (2 + 2) → ℂ) (β β' : ℝ → ℂ), SFun f → SFun f' → Continuous β → HasCompactSupport β → Continuous β' → HasCompactSupport β' →
      ∀ v v' : L2 μ, Reps μ v (theta β f) → Reps μ v' (theta β' f') →
      ⟪v, v'⟫_ℂ = c * (volN K * (∫ t, conj (β t) * β' t) * (∫ k : KG K (2 + 2), pm μ₂ f f' k k ∂κ) +
        ∫ t : ℝ, ∫ k : KG K (2 + 2), ∫ X, conj (β t) * β' (HH (w0 K * nn X * k.1) - t) * Complex.exp (2 * (HH (w0 K * nn X * k.1) : ℂ)) *
          pw μ₂ f f' k (w0 K * nn X * k.1) ∂unipMeasure K (2 + 2) 2 ∂κ) := by
  intro K _ _ μ _ μ₂ _ κ _ c hU f f' β β' hf hf' hβ hβs hβ' hβs' v v' hv hv'
  obtain ⟨hP, hB, hD⟩ := bfFun f β hf hβ hβs
  obtain ⟨hP', hB', hD'⟩ := bfFun f' β' hf' hβ' hβs'
  obtain ⟨-, hc', hi', -⟩ := thBasic μ _ hP'.cont hP'.rat hB'
  obtain ⟨hI, hE⟩ := (master μ μ₂ κ c hU _ hP.cont hP.rat hB hD v v' hv).2.2 _ hc' hi' hv'
  haveI := isFiniteMeasure_quotientMeasure μ₂
  haveI : IsFiniteMeasure (fd μ₂) := isFiniteMeasure_restrict.2 (measure_fundamentalDomain_pos_lt_top (Gam K 2) μ₂).2.ne
  haveI : CompactSpace (KG K (2 + 2)) := isCompact_iff_compactSpace.1 ((blkLaws (K := K)).2.2.2.2.2.2.2.2.2.2.2 (2 + 2)).1
  haveI : IsFiniteMeasure κ := CompactSpace.isFiniteMeasure
  haveI : SecondCountableTopology (KG K (2 + 2)) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨C', hC'⟩ := hf'.bdd
  have hbd : ∀ g g', ‖conj (f g) * f' g'‖ ≤ C * C' := fun g g' => by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  obtain ⟨hu, hus⟩ := cont_u hβ hβs hβ' hβs' (fun (k : KG K (2 + 2)) X => HH (w0 K * nn X * k.1))
    ((hpSpec (K := K)).2.2.2.1.comp' cont_w) fun R => by
      obtain ⟨S, hS, hS'⟩ := (longCell (K := K)).2 R
      exact ⟨S, hS, fun X k => hS' X k.1 k.2⟩
  have hb := (cont_b hf.cont hf'.cont (Z := KG K (2 + 2)) continuous_subtype_val continuous_subtype_val).1
  have hb' := (cont_b hf.cont hf'.cont (Z := KG K (2 + 2) × (UPos (2 + 2) 2 → 𝔸[K]))
    (continuous_subtype_val.comp' continuous_fst) cont_w).2
  have key := twoC (fd μ₂) κ (unipMeasure K (2 + 2) 2) (fun t => volN K * (conj (β t) * β' t))
    (continuous_const.mul ((Complex.continuous_conj.comp hβ).mul hβ')) hβs'.mul_left.mul_left
    (fun x y k => conj (f (lv x y 0 * k.1)) * f' (lv x y 0 * k.1)) hb (C * C') (fun _ _ _ => hbd _ _)
    (fun t k X => conj (β t) * β' (HH (w0 K * nn X * k.1) - t) * Complex.exp (2 * (HH (w0 K * nn X * k.1) : ℂ))) hu hus
    (fun x y k X => conj (f (lv x y 0 * k.1)) * f' (lv y x 0 * (w0 K * nn X * k.1))) hb' (C * C') (fun _ _ _ _ => hbd _ _)
  rw [integral_const_mul] at key
  rw [hE, parM, five _ _ _ _ _ _ hI]
  refine congrArg (fun z : ℂ => c * z) (Eq.trans ?_ key)
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
  beta_reduce
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun k => inner_eq hf hf' hβ' hβs' x y t k.1 k.2)
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
