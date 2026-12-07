-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.partialL_converges_meromorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:33.328016+00:00
-- url     : https://prove2.me/submissions/3bde5ba4-c07d-41f1-b4a7-e20b488cdb6a

import Mathlib
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
import Theorems.hex_e3.hex_d6.Thm_GroundTheory_Automorphic_GJStandardL_continuous_globalMatrixCoeff
import Theorems.hex_9d.hex_ad.Thm_GroundTheory_Automorphic_GJStandardL_hasProd_compl_of_hasProd
import Theorems.hex_2b.hex_ae.Thm_GroundTheory_Automorphic_GJStandardL_differentiable_detPow
import Theorems.hex_82.hex_9f.Thm_P2M_GroundTheory_Automorphic_GJStandardL_detPow_ne_zero__5aee9457330f
import Theorems.hex_13.hex_de.Thm_GroundTheory_Automorphic_GJStandardL_archComp_prodEquiv_symm
import Theorems.hex_ba.hex_d3.Thm_GroundTheory_Automorphic_GJStandardL_localComp_prodEquiv_symm
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_9a.hex_42.Thm_GroundTheory_Automorphic_GJGlobal_coe_ratEquiv
import Theorems.hex_12.hex_7e.Thm_GroundTheory_Automorphic_GJGlobal_globalZeta_entire_functionalEquation
import Theorems.hex_8a.hex_10.Thm_GroundTheory_Automorphic_GJStandardL_exists_archBump
import Theorems.hex_77.hex_41.Thm_GroundTheory_Automorphic_GJStandardL_exists_localBump
import Theorems.hex_87.hex_bf.Thm_GroundTheory_Automorphic_GJStandardL_finConst_pos
import Theorems.hex_ee.hex_62.Thm_GroundTheory_Automorphic_GJStandardL_finite_setOf_not_mem
import Theorems.hex_12.hex_9b.Thm_GroundTheory_Automorphic_GJStandardL_globalZeta_eq_euler
import Theorems.hex_e8.hex_37.Thm_GroundTheory_Automorphic_GJStandardL_integrable_factor_finite
import Theorems.hex_c0.hex_66.Thm_GroundTheory_Automorphic_GJStandardL_localHaar_integralGL
import Theorems.hex_dd.hex_92.Thm_GroundTheory_Automorphic_GJStandardL_localIntegrand_eq_one
import Theorems.hex_06.hex_2e.Thm_GroundTheory_Automorphic_GJStandardL_matrixTensor_mem
import Theorems.hex_50.hex_96.Thm_GroundTheory_Automorphic_GJStandardL_prodConst_pos
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_84.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_LFunction_eq_prod_of_isSatakeParameter
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_00.hex_61.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIntegral_sphericalCoeff_of_integrable
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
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
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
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
import Theorems.hex_41.hex_e4.Thm_P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GJGlobal.coe_ratEquiv
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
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
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (hn : 2 ≤ n) (μ : Measure (Reduction.normOneGL K n))
    [μ.IsHaarMeasure] {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ} (h₁ : φ₁ ∈ AutomorphicForm.cuspForms K n)
    (h₂ : φ₂ ∈ AutomorphicForm.cuspForms K n)
    (hA : ∀ (t : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      φ₁ (Reduction.centralSection K n t * x) = φ₁ x)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (hξ : ∀ v, ξ v ∈ smoothVectors (π v))
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    (hirr : ∀ v ∉ S, (π v).IsIrreducible) (hadm : ∀ v ∉ S, IsAdmissible (π v))
    (z : HeightOneSpectrum (𝓞 K) → Fin n → ℂˣ)
    (hz : ∀ v ∉ S, Spherical.IsSatakeParameter (F := v.adicCompletion K) (π v) (localHaar n v) (z v))
    (fi : AdelicGLn.InfiniteAdelicGL K n → ℂ)
    (hf : ∀ g, GJGlobal.matrixCoeff μ φ₁ φ₂ g = fi (archComp K n g) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)
        (localComp n v g))
    (hf0 : ∃ g, GJGlobal.matrixCoeff μ φ₁ φ₂ g ≠ 0) :
    ∃ σ : ℝ, (∀ s : ℂ, σ < s.re →
        (∀ v ∉ S, ∀ i, ‖(z v i : ℂ) * qs (v.adicCompletion K) s‖ < 1) ∧
        (∀ v ∉ S, LFunction (F := v.adicCompletion K) (π v) s = ∏ i, (1 - (z v i : ℂ) * qs (v.adicCompletion K) s)⁻¹) ∧
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
          LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (π v) s) (partialL S π s)) ∧
      ∃ Λ D : ℂ → ℂ, Differentiable ℂ Λ ∧ Differentiable ℂ D ∧ (∃ s, D s ≠ 0) ∧
        ∀ s : ℂ, σ < s.re → Λ s = D s * partialL S π s := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set f := GJGlobal.matrixCoeff μ φ₁ φ₂ with hfdef
  have hfc : Continuous f := continuous_globalMatrixCoeff hn0 μ h₁ h₂ hA
  obtain ⟨g₀, hg₀⟩ := hf0
  set c₀ := ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) (localComp n v g₀) with hc₀
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) (localComp n v g₀)).Finite := by
    refine ((finite_setOf_not_mem g₀).union S.finite_toSet).subset fun v hv ↦ ?_
    by_contra hc
    simp only [mem_union, Finset.mem_coe, not_or] at hc
    have hK : localComp n v g₀ ∈ integralGL (v.adicCompletion K) n := by
      by_contra h
      exact hc.1 h
    apply hv
    show ℓ v (π v (localComp n v g₀) (ξ v)) = 1
    rw [(hsph v hc.2).1 _ hK, (hsph v hc.2).2]
  rw [hf g₀] at hg₀
  have hfi0 : fi (archComp K n g₀) ≠ 0 := left_ne_zero_of_mul hg₀
  have hc₀0 : c₀ ≠ 0 := right_ne_zero_of_mul hg₀
  have hloc0 : ∀ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) (localComp n v g₀) ≠ 0 :=
    fun v h ↦ hc₀0 (finprod_eq_zero _ v h hsupp)

  have hfic : Continuous fi := by
    have key : ∀ x, fi x = f ((AdelicGLn.prodEquiv K n).symm (x, finComp K n g₀)) / c₀ := by
      intro x
      have : f ((AdelicGLn.prodEquiv K n).symm (x, finComp K n g₀)) = fi x * c₀ := by
        rw [hf, archComp_prodEquiv_symm]
        simp_rw [localComp_prodEquiv_symm]
        rfl
      rw [this, mul_div_cancel_right₀ _ hc₀0]
    have hc : Continuous fun x ↦ f ((AdelicGLn.prodEquiv K n).symm (x, finComp K n g₀)) / c₀ :=
      (hfc.comp ((AdelicGLn.prodEquiv K n).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).div_const c₀
    exact hc.congr fun x ↦ (key x).symm

  set μi : Measure (AdelicGLn.InfiniteAdelicGL K n) := Measure.haar
  obtain ⟨φ, -, hφne, hZd, s₁, hs₁⟩ := exists_archBump μi hfic hfi0
  have hbump : ∀ v ∈ S, ∃ Φ : Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ, IsSchwartzBruhat Φ ∧
      ∃ a : ℂ, a ≠ 0 ∧ ∀ s : ℂ,
        Integrable (fun g : GL (Fin n) (v.adicCompletion K) ↦ Φ (g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) *
          Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g * detPow g (s + ((n : ℂ) - 1) / 2)) (localHaar n v) ∧
        ∫⁻ g : GL (Fin n) (v.adicCompletion K), ‖Φ (g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) *
          Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g * detPow g (s + ((n : ℂ) - 1) / 2)‖ₑ ∂localHaar n v ≠ 0 ∧
        zetaIntegral (localHaar n v) Φ (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s =
          a * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2) :=
    fun v _ ↦ exists_localBump (localHaar n v) (π v) (hξ v) (ℓ v) (hloc0 v)
  choose Φb hΦbSB a ha hΦb using hbump
  set Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ :=
    fun v ↦ if h : v ∈ S then Φb v h else integralIndicator (v.adicCompletion K) n with hΦdef
  have hΦS : ∀ v (hv : v ∈ S), Φ v = Φb v hv := fun v hv ↦ by simp only [hΦdef, dif_pos hv]
  have hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v) := fun v hv ↦ by rw [hΦS v hv]; exact hΦbSB v hv
  have hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n :=
    fun v hv ↦ by simp only [hΦdef, dif_neg hv]
  have hΦmem := matrixTensor_mem φ S Φ hSB hS0
  set aa : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦ if h : v ∈ S then a v h else 1 with haa
  have haaS : ∀ v (hv : v ∈ S), aa v = a v hv := fun v hv ↦ by simp only [haa, dif_pos hv]

  set ν : Measure (AdelicGLn.AdelicGL K n) := Measure.haar
  obtain ⟨σ₀, Λ, -, hΛ, -, hZ, -, -⟩ :=
    GJGlobal.globalZeta_entire_functionalEquation hn μ ν h₁ h₂ hA hΦmem
  set c : ℂ := (((prodConst ν μi : ℝ) * finConst K n : ℝ) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact_mod_cast (mul_pos (NNReal.coe_pos.2 (prodConst_pos ν μi)) finConst_pos).ne'
  set D : ℂ → ℂ := fun s ↦ c * archZeta μi φ fi s *
    ∏ v ∈ S, (aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2)) with hDdef
  have hmain : ∀ s : ℂ, σ₀ < s.re →
      (∀ v ∉ S, ∀ i, ‖(z v i : ℂ) * qs (v.adicCompletion K) s‖ < 1) ∧
      (∀ v ∉ S, LFunction (F := v.adicCompletion K) (π v) s = ∏ i, (1 - (z v i : ℂ) * qs (v.adicCompletion K) s)⁻¹) ∧
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
          LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (π v) s) (partialL S π s) ∧
      Λ s = D s * partialL S π s := by
    intro s hs
    obtain ⟨hint, hΛs⟩ := hZ s hs
    obtain ⟨hE, hE2⟩ := globalZeta_eq_euler ν μi φ hSB hS0 hξ hsph hfic hf hint
    have hAne : ¬ (archIntegrand φ fi s =ᵐ[μi] 0) := by
      intro h0
      apply hφne s
      have h0' : (fun x ↦ ‖archIntegrand φ fi s x‖ₑ) =ᵐ[μi] 0 :=
        h0.mono fun x hx ↦ by simp [hx]
      rw [lintegral_congr_ae h0']
      simp
    obtain ⟨hBint, hP⟩ := hE2 hAne
    have hlocint : ∀ v, Integrable (localIntegrand Φ π ξ ℓ s v) (localHaar n v) :=
      integrable_factor_finite (localIntegrand Φ π ξ ℓ s)
        (fun v ↦ (continuous_localIntegrand' hSB hS0 hξ s v).measurable)
        (by
          filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv k hk
          exact localIntegrand_eq_one hS0 hsph s hv hk)
        (fun y ↦ rfl) hBint (fun v hv ↦ by
          by_cases hvS : v ∈ S
          · have := (hΦb v hvS s).2.1
            simp only [localIntegrand, hΦS v hvS]
            exact this
          · exact absurd (fun k hk ↦ localIntegrand_eq_one hS0 hsph s hvS hk) hv)

    have hun : ∀ v ∉ S, (∀ i, ‖(z v i : ℂ) * qs (v.adicCompletion K) s‖ < 1) ∧
        zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s =
          ∏ i, (1 - (z v i : ℂ) * qs (v.adicCompletion K) s)⁻¹ := by
      intro v hv
      have hint_v : Integrable (fun g : GL (Fin n) (v.adicCompletion K) ↦
          integralIndicator (v.adicCompletion K) n (g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) *
            Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g * detPow g (s + ((n : ℂ) - 1) / 2)) (localHaar n v) := by
        refine (hlocint v).congr (Eventually.of_forall fun g ↦ ?_)
        simp only [localIntegrand, hS0 v hv]
      obtain ⟨hw, heq⟩ := zetaIntegral_sphericalCoeff_of_integrable (localHaar n v) (hz v hv)
        (hsph v hv).1 (hsph v hv).2 hint_v
      refine ⟨hw, ?_⟩
      rw [hS0 v hv, heq, measureReal_def, localHaar_integralGL]
      simp
    have hL : ∀ v ∉ S, LFunction (F := v.adicCompletion K) (π v) s = ∏ i, (1 - (z v i : ℂ) * qs (v.adicCompletion K) s)⁻¹ := by
      intro v hv
      have := hirr v hv
      have hK : fixedVectors (π v) (integralGL (v.adicCompletion K) n) ≠ ⊥ := by
        intro h
        have hmem := (hsph v hv).1
        rw [h, Submodule.mem_bot] at hmem
        have := (hsph v hv).2
        rw [hmem, map_zero] at this
        exact zero_ne_one this
      exact LFunction_eq_prod_of_isSatakeParameter (hadm v hv) hK (localHaar n v) (hz v hv) s

    have hram : ∀ v ∈ S, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s =
        aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2) := by
      intro v hv
      rw [hΦS v hv, haaS v hv]
      exact (hΦb v hv s).2.2
    have hram0 : ∀ v ∈ S, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s ≠ 0 := by
      intro v hv
      rw [hram v hv, haaS v hv]
      exact mul_ne_zero (ha v hv) (detPow_ne_zero' _ _)
    have hcompl := hasProd_compl_of_hasProd hP S hram0
    have hcompl' : HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
          LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (π v) s)
        ((∏' v, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s) /
          ∏ v ∈ S, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s) := by
      refine hcompl.congr_fun fun v ↦ ?_
      rw [(hun v v.2).2, hL v v.2]
    have hpL : partialL S π s = (∏' v, zetaIntegral (localHaar n v) (Φ v)
        (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s) /
          ∏ v ∈ S, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s :=
      hcompl'.tprod_eq
    refine ⟨fun v hv ↦ (hun v hv).1, hL, hpL ▸ hcompl', ?_⟩
    have hS0' : ∏ v ∈ S, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s ≠ 0 :=
      Finset.prod_ne_zero_iff.2 hram0
    rw [← hΛs, hE, hpL, hDdef]
    simp only
    rw [← Finset.prod_congr rfl hram]
    field_simp
    rw [hcdef]
    ring
  refine ⟨σ₀, fun s hs ↦ ⟨(hmain s hs).1, (hmain s hs).2.1, (hmain s hs).2.2.1⟩, Λ, D, hΛ, ?_, ⟨s₁, ?_⟩,
    fun s hs ↦ (hmain s hs).2.2.2⟩
  · have hprod : Differentiable ℂ fun s : ℂ ↦
        ∏ v ∈ S, (aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2)) := by
      have := Differentiable.finsetProd (u := S)
        (f := fun v (s : ℂ) ↦ aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2))
        fun v _ ↦ (differentiable_const _).mul (differentiable_detPow _ _)
      have heq : (fun s : ℂ ↦ ∏ v ∈ S, (aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2))) =
          ∏ v ∈ S, fun s : ℂ ↦ aa v * detPow (localComp n v g₀) (s + ((n : ℂ) - 1) / 2) := by
        funext s
        rw [Finset.prod_apply]
      rw [heq]
      exact this
    exact (hZd.const_mul c).mul hprod
  · refine mul_ne_zero (mul_ne_zero hc hs₁) (Finset.prod_ne_zero_iff.2 fun v hv ↦ ?_)
    rw [haaS v hv]
    exact mul_ne_zero (ha v hv) (detPow_ne_zero' _ _)
end GroundTheory.Automorphic.GJStandardL
