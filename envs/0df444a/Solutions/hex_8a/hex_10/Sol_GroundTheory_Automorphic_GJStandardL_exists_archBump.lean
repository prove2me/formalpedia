-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.exists_archBump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:01.869021+00:00
-- url     : https://prove2.me/submissions/282e3cf9-617a-44d1-b86c-dfc1b624f74f

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_8c.hex_c0.Thm_GroundTheory_Automorphic_GJStandardL_isOpenEmbedding_val_infiniteAdelicGL
import Theorems.hex_c7.hex_d9.Thm_GroundTheory_Automorphic_GJStandardL_archAbsDet_pos
import Theorems.hex_90.hex_d3.Thm_GroundTheory_Automorphic_GJStandardL_continuous_archAbsDet
import Theorems.hex_4c.hex_22.Thm_GroundTheory_Automorphic_GJStandardL_continuous_archDetPow
import Theorems.hex_45.hex_b0.Thm_GroundTheory_Automorphic_GJStandardL_archDetPow_ne_zero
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
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_9a.hex_42.Thm_GroundTheory_Automorphic_GJGlobal_coe_ratEquiv
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f7.hex_ba.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_add
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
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
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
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
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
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
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (μ : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μ.IsHaarMeasure]
    {f : AdelicGLn.InfiniteAdelicGL K n → ℂ} (hf : Continuous f) {x₀ : AdelicGLn.InfiniteAdelicGL K n}
    (h0 : f x₀ ≠ 0) :
    ∃ φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ), (∀ s, Integrable (archIntegrand φ f s) μ) ∧
      (∀ s, ∫⁻ x, ‖archIntegrand φ f s x‖ₑ ∂μ ≠ 0) ∧ Differentiable ℂ (archZeta μ φ f) ∧
      ∃ s, archZeta μ φ f s ≠ 0 := by
  set J : AdelicGLn.InfiniteAdelicGL K n → (Fin n × Fin n → mixedSpace K) :=
    fun x ↦ archEntries K n (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) with hJdef
  have hJ : IsOpenEmbedding J :=
    (archEntries K n).isOpenEmbedding.comp (isOpenEmbedding_val_infiniteAdelicGL K n)
  set c₀ : ℂ := f x₀ with hc₀
  set W : Set (AdelicGLn.InfiniteAdelicGL K n) := {x | 0 < (starRingEnd ℂ c₀ * f x).re} with hWdef
  have hWo : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hf))
  have hc₀re : 0 < (starRingEnd ℂ c₀ * c₀).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_pos (norm_pos_iff.2 h0) 2
  have hx₀W : x₀ ∈ W := hc₀re
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hJ.isOpenMap W hWo) (J x₀) ⟨x₀, hx₀W, rfl⟩
  let ψ : ContDiffBump (J x₀) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hψc : HasCompactSupport fun y ↦ (ψ y : ℂ) := ψ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y ↦ (ψ y : ℂ) := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  set φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ) := hψc.toSchwartzMap hψd with hφdef
  have hsub : closedBall (J x₀) (ε / 2) ⊆ J '' W := fun y hy ↦
    hball (closedBall_subset_ball (by linarith) hy)
  have hKc : IsCompact (J ⁻¹' closedBall (J x₀) (ε / 2)) := by
    rw [hJ.isEmbedding.isCompact_iff, image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
    exact isCompact_closedBall _ _
  have hψzero : ∀ x, x ∉ J ⁻¹' closedBall (J x₀) (ε / 2) → ψ (J x) = 0 := by
    intro x hx
    by_contra h
    have : J x ∈ Function.support ψ := h
    rw [ψ.support_eq] at this
    exact hx (ball_subset_closedBall this)
  have hψW : ∀ x, ψ (J x) ≠ 0 → x ∈ W := by
    intro x hx
    have : J x ∈ Function.support ψ := hx
    rw [ψ.support_eq] at this
    obtain ⟨y, hy, hyx⟩ := hball (ball_subset_ball (show ψ.rOut ≤ ε from by show ε / 2 ≤ ε; linarith) this)
    rwa [← hJ.injective hyx]
  have hcontψ : Continuous fun x ↦ (ψ (J x) : ℂ) :=
    Complex.continuous_ofReal.comp (ψ.continuous.comp hJ.continuous)
  have hint_eq : ∀ s x, archIntegrand φ f s x =
      (ψ (J x) : ℂ) * f x * archDetPow x (s + ((n : ℂ) - 1) / 2) := fun s x ↦ rfl
  have hcont : ∀ s, Continuous (archIntegrand φ f s) := fun s ↦ by
    have : archIntegrand φ f s = fun x ↦ (ψ (J x) : ℂ) * f x * archDetPow x (s + ((n : ℂ) - 1) / 2) :=
      funext (hint_eq s)
    rw [this]
    exact (hcontψ.mul hf).mul (continuous_archDetPow _)
  have hcs : ∀ s, HasCompactSupport (archIntegrand φ f s) := fun s ↦
    HasCompactSupport.intro hKc fun x hx ↦ by
      rw [hint_eq, hψzero x hx, Complex.ofReal_zero, zero_mul, zero_mul]
  have hInt : ∀ s, Integrable (archIntegrand φ f s) μ := fun s ↦
    (hcont s).integrable_of_hasCompactSupport (hcs s)
  have hψ₀ : ψ (J x₀) = 1 := ψ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hne₀ : ∀ s, archIntegrand φ f s x₀ ≠ 0 := fun s ↦ by
    rw [hint_eq, hψ₀, Complex.ofReal_one, one_mul]
    exact mul_ne_zero h0 (archDetPow_ne_zero _ _)
  refine ⟨φ, hInt, fun s hzero ↦ ?_, ?_, ?_⟩
  · have hae := (lintegral_eq_zero_iff' (hcont s).enorm.aemeasurable).1 hzero
    have hae' : archIntegrand φ f s =ᵐ[μ] 0 := hae.mono fun x hx ↦ enorm_eq_zero.1 hx
    have := (Continuous.ae_eq_iff_eq μ (hcont s) continuous_const).1 hae'
    exact hne₀ s (congrFun this x₀)
  ·
    intro s₀
    set c' : ℂ := ((n : ℂ) - 1) / 2 with hc'
    set σ : ℝ := (s₀ + c').re with hσ
    set A : AdelicGLn.InfiniteAdelicGL K n → ℝ := archAbsDet with hAdef
    have hA : ∀ x, 0 < A x := archAbsDet_pos
    have hAc : Continuous A := continuous_archAbsDet
    set g : AdelicGLn.InfiniteAdelicGL K n → ℂ := fun x ↦ (ψ (J x) : ℂ) * f x with hg
    have hgc : Continuous g := hcontψ.mul hf
    set F' : ℂ → AdelicGLn.InfiniteAdelicGL K n → ℂ :=
      fun s x ↦ g x * ((A x : ℂ) ^ (s + c') * Complex.log (A x)) with hF'
    set bound : AdelicGLn.InfiniteAdelicGL K n → ℝ :=
      fun x ↦ ‖g x‖ * (A x ^ (σ - 1) + A x ^ (σ + 1)) * |Real.log (A x)| with hbound
    have hderiv : ∀ x, ∀ s ∈ ball s₀ 1, HasDerivAt (fun s ↦ archIntegrand φ f s x) (F' s x) s := by
      intro x s _
      have h1 : HasDerivAt (fun s : ℂ ↦ (A x : ℂ) ^ (s + c'))
          ((A x : ℂ) ^ (s + c') * Complex.log (A x) * 1) s :=
        ((hasDerivAt_id s).add_const c').const_cpow (Or.inl (by exact_mod_cast (hA x).ne'))
      have h2 := h1.const_mul (g x)
      simp only [mul_one] at h2
      exact h2
    have hbd : ∀ x, ∀ s ∈ ball s₀ 1, ‖F' s x‖ ≤ bound x := by
      intro x s hs
      have hre : |s.re - s₀.re| < 1 := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans_lt (by rwa [mem_ball, dist_eq_norm] at hs)
      have hnorm1 : ‖(A x : ℂ) ^ (s + c')‖ = A x ^ (s + c').re :=
        Complex.norm_cpow_eq_rpow_re_of_pos (hA x) _
      have hnorm2 : ‖Complex.log (A x : ℂ)‖ = |Real.log (A x)| := by
        rw [← Complex.ofReal_log (hA x).le, Complex.norm_real, Real.norm_eq_abs]
      have hexp : (s + c').re = s.re + c'.re := Complex.add_re _ _
      have hσ' : σ = s₀.re + c'.re := Complex.add_re _ _
      have hrpow : A x ^ (s + c').re ≤ A x ^ (σ - 1) + A x ^ (σ + 1) := by
        rw [abs_lt] at hre
        by_cases h1 : 1 ≤ A x
        · calc A x ^ (s + c').re ≤ A x ^ (σ + 1) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by rw [hexp, hσ']; linarith)
            _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg (hA x).le _)
        · push Not at h1
          calc A x ^ (s + c').re ≤ A x ^ (σ - 1) :=
                Real.rpow_le_rpow_of_exponent_ge (hA x) h1.le (by rw [hexp, hσ']; linarith)
            _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg (hA x).le _)
      simp only [hF', hbound, norm_mul, hnorm1, hnorm2]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)) (norm_nonneg _)
    have hboundc : Continuous bound :=
      ((continuous_norm.comp hgc).mul ((hAc.rpow_const fun x ↦ Or.inl (hA x).ne').add
        (hAc.rpow_const fun x ↦ Or.inl (hA x).ne'))).mul (hAc.log fun x ↦ (hA x).ne').abs
    have hbint : Integrable bound μ := by
      refine hboundc.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc fun x hx ↦ ?_)
      simp only [hbound, hg, hψzero x hx, Complex.ofReal_zero, zero_mul, norm_zero]
    have hF'c : Continuous (F' s₀) :=
      hgc.mul ((continuous_archDetPow (s₀ + c')).mul
        ((Complex.continuous_ofReal.comp hAc).clog fun x ↦ Complex.ofReal_mem_slitPlane.2 (hA x)))
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s x ↦ archIntegrand φ f s x) (x₀ := s₀) (ball_mem_nhds s₀ one_pos)
      (Filter.Eventually.of_forall fun s ↦ (hcont s).aestronglyMeasurable) (hInt s₀) (F' := F')
      hF'c.aestronglyMeasurable (ae_of_all _ fun x s hs ↦ hbd x s hs) hbint
      (ae_of_all _ fun x s hs ↦ hderiv x s hs)
    exact key.2.differentiableAt
  ·
    refine ⟨-(((n : ℂ) - 1) / 2), fun hz ↦ ?_⟩
    have hint1 : ∀ x, archIntegrand φ f (-(((n : ℂ) - 1) / 2)) x = (ψ (J x) : ℂ) * f x := fun x ↦ by
      rw [hint_eq, neg_add_cancel, archDetPow, Complex.cpow_zero, mul_one]
    set r : AdelicGLn.InfiniteAdelicGL K n → ℝ := fun x ↦ ψ (J x) * (starRingEnd ℂ c₀ * f x).re with hr
    have hr_eq : ∀ x, (starRingEnd ℂ c₀ * archIntegrand φ f (-(((n : ℂ) - 1) / 2)) x).re = r x := fun x ↦ by
      rw [hint1, mul_left_comm, Complex.re_ofReal_mul]
    have hrc : Continuous r :=
      (ψ.continuous.comp hJ.continuous).mul (Complex.continuous_re.comp (continuous_const.mul hf))
    have hr0 : 0 ≤ r := fun x ↦ by
      by_cases hx : ψ (J x) = 0
      · simp only [hr, hx, zero_mul, Pi.zero_apply, le_refl]
      · exact mul_nonneg ψ.nonneg (hψW x hx).le
    have hrint : Integrable r μ := by
      refine hrc.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc fun x hx ↦ ?_)
      simp only [hr, hψzero x hx, zero_mul]
    have hpos : 0 < ∫ x, r x ∂μ := by
      rw [integral_pos_iff_support_of_nonneg hr0 hrint]
      refine hrc.isOpen_support.measure_pos μ ⟨x₀, ?_⟩
      show r x₀ ≠ 0
      simp only [hr, hψ₀, one_mul]
      exact hc₀re.ne'
    have hre := integral_re ((hInt (-(((n : ℂ) - 1) / 2))).const_mul (starRingEnd ℂ c₀))
    simp only [RCLike.re_to_complex] at hre
    have heq : ∫ x, r x ∂μ = (starRingEnd ℂ c₀ * archZeta μ φ f (-(((n : ℂ) - 1) / 2))).re := by
      rw [archZeta, ← integral_const_mul, ← hre]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hr_eq x).symm)
    rw [hz, mul_zero, Complex.zero_re] at heq
    linarith
end GroundTheory.Automorphic.GJStandardL
