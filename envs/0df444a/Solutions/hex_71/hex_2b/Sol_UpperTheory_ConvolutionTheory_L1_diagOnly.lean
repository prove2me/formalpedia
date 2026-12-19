-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.diagOnly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:50.13824+00:00
-- url     : https://prove2.me/submissions/130c4ece-15c8-4ea8-af89-4e4bd001d796

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_DiagOnly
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
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one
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
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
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
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
section SlopeTestRemainingChoices
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem prj_fd (Z : Submodule ℂ H) [FiniteDimensional ℂ Z] : prj Z = Z.starProjection := by
  have h : Z.topologicalClosure = Z :=
    (Submodule.closed_of_finiteDimensional Z).submodule_topologicalClosure_eq
  have key : ∀ (K : Submodule ℂ H) [K.HasOrthogonalProjection], K = Z →
      K.starProjection = Z.starProjection := by
    intro K _ hK
    subst hK
    rfl
  exact key _ h
private theorem cmp_coe (Z : Submodule ℂ H) [FiniteDimensional ℂ Z] (T : H →L[ℂ] H) (z : Z) :
    ((P2M_DiagOnly_cmp Z T z : Z) : H) = Z.starProjection (T z) := rfl
private theorem trOn_fd (Z : Submodule ℂ H) [FiniteDimensional ℂ Z] (T : H →L[ℂ] H) :
    trOn Z T = LinearMap.trace ℂ Z (P2M_DiagOnly_cmp Z T) := by
  let b := stdOrthonormalBasis ℂ Z
  rw [LinearMap.trace_eq_sum_inner _ b]
  unfold trOn trace
  rw [prj_fd]
  have hP : ∀ x : H, Z.starProjection x = ∑ j, ⟪(b j : H), x⟫_ℂ • (b j : H) := by
    intro x
    rw [b.starProjection_eq_sum_rankOne]
    simp [InnerProductSpace.rankOne_apply]
  have hterm : ∀ e : H, ⟪e, (Z.starProjection ∘L T ∘L Z.starProjection) e⟫_ℂ =
      ∑ j, ⟪(b j : H), e⟫_ℂ * ⟪e, Z.starProjection (T (b j))⟫_ℂ := by
    intro e
    simp only [ContinuousLinearMap.comp_apply]
    rw [hP e]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  have hs : HasSum (fun i => ⟪stdHilbertBasis ℂ H i,
      (Z.starProjection ∘L T ∘L Z.starProjection) (stdHilbertBasis ℂ H i)⟫_ℂ)
      (∑ j, ⟪(b j : H), Z.starProjection (T (b j))⟫_ℂ) := by
    simp_rw [hterm]
    exact hasSum_sum fun j _ => (stdHilbertBasis ℂ H).hasSum_inner_mul_inner _ _
  rw [hs.tsum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_inner, cmp_coe]
private theorem trace_cut {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] {ι : Type} (s : Finset ι) (a a' : ι → Module.End ℂ Z)
    (T Q : Module.End ℂ Z) (hT : ∀ j ∈ s, a j * T = T * a' j)
    (ha : ∀ j ∈ s, ∀ i ∈ s, Commute (a j) (a i)) (ha' : ∀ j ∈ s, ∀ i ∈ s, Commute (a j) (a' i))
    (hQ : ∀ j ∈ s, Commute (a j) Q)
    (hs : ∀ j ∈ s, LinearMap.IsSymmetric (a j)) (hs' : ∀ j ∈ s, LinearMap.IsSymmetric (a' j))
    (hQs : LinearMap.IsSymmetric Q) (hQQ : Q * Q = Q)
    (hQd : ∀ j ∈ s, Q * (a j - a' j) = 0)
    (hker : ∀ z, (∀ j ∈ s, a j z = a' j z) → Q z = z) :
    LinearMap.trace ℂ Z T = LinearMap.trace ℂ Z (T * Q) := by
  set M : Module.End ℂ Z := ∑ j ∈ s, (a j - a' j) * (a j - a' j) + Q with hM
  have hds : ∀ j ∈ s, LinearMap.IsSymmetric (a j - a' j) := fun j hj x y => by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hs j hj x y, hs' j hj x y]
  have hinj : LinearMap.ker M = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h1 : ⟪z, M z⟫_ℂ = ∑ j ∈ s, ((‖(a j - a' j) z‖ ^ 2 : ℝ) : ℂ) + ((‖Q z‖ ^ 2 : ℝ) : ℂ) := by
      have hq : ⟪z, Q z⟫_ℂ = ((‖Q z‖ ^ 2 : ℝ) : ℂ) := by
        have : ⟪z, Q z⟫_ℂ = ⟪z, Q (Q z)⟫_ℂ := by
          rw [← Module.End.mul_apply, hQQ]
        rw [this, ← hQs z (Q z), inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [hM, LinearMap.add_apply, LinearMap.sum_apply, inner_add_right, inner_sum, hq]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Module.End.mul_apply, ← hds j hj z, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hz, inner_zero_right] at h1
    have h2 : ∑ j ∈ s, ‖(a j - a' j) z‖ ^ 2 + ‖Q z‖ ^ 2 = 0 := by
      exact_mod_cast h1.symm
    have hn : 0 ≤ ∑ j ∈ s, ‖(a j - a' j) z‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hq0 : ‖Q z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q z‖]
    have hd0 : ∑ j ∈ s, ‖(a j - a' j) z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q z‖]
    have hd : ∀ j ∈ s, a j z = a' j z := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 hd0 j hj
      have h3 : (a j - a' j) z = 0 := by simpa using this
      exact sub_eq_zero.1 h3
    rw [← hker z hd]
    simpa using hq0
  obtain ⟨u, hu⟩ : IsUnit M := (LinearMap.isUnit_iff_ker_eq_bot M).2 hinj
  set c : Module.End ℂ Z := ((u⁻¹ : (Module.End ℂ Z)ˣ) : Module.End ℂ Z) with hc
  have hMc : M * c = 1 := by rw [hc, ← hu]; exact u.mul_inv
  have hcomM : ∀ j ∈ s, Commute (a j) M := by
    intro j hj
    refine Commute.add_right (Commute.sum_right _ _ _ fun i hi => ?_) (hQ j hj)
    have : Commute (a j) (a i - a' i) := (ha j hj i hi).sub_right (ha' j hj i hi)
    exact this.mul_right this
  have hcomc : ∀ j ∈ s, Commute (a j) c := by
    intro j hj
    have : Commute (a j) (u : Module.End ℂ Z) := by rw [hu]; exact hcomM j hj
    exact this.units_inv_right
  have hzero : ∀ j ∈ s, LinearMap.trace ℂ Z (T * ((a j - a' j) * (a j - a' j) * c)) = 0 := by
    intro j hj
    set x := (a j - a' j) * c with hx
    have hxc : Commute (a j) x :=
      ((ha j hj j hj).sub_right (ha' j hj j hj)).mul_right (hcomc j hj)
    have e1 : T * ((a j - a' j) * (a j - a' j) * c) = T * a j * x - T * a' j * x := by
      rw [hx]; noncomm_ring
    rw [e1, map_sub, ← hT j hj, mul_assoc (a j), LinearMap.trace_mul_comm ℂ (a j),
      mul_assoc T, mul_assoc T, hxc.eq, sub_self]
  have hQM : Q * M = Q := by
    have : Q * ∑ j ∈ s, (a j - a' j) * (a j - a' j) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← mul_assoc, hQd j hj, zero_mul]
    rw [hM, mul_add, this, zero_add, hQQ]
  have hQc : Q * c = Q := by
    calc Q * c = Q * M * c := by rw [hQM]
      _ = Q := by rw [mul_assoc, hMc, mul_one]
  calc LinearMap.trace ℂ Z T = LinearMap.trace ℂ Z (T * (M * c)) := by rw [hMc, mul_one]
    _ = ∑ j ∈ s, LinearMap.trace ℂ Z (T * ((a j - a' j) * (a j - a' j) * c))
          + LinearMap.trace ℂ Z (T * (Q * c)) := by
        rw [hM, add_mul, mul_add, map_add, Finset.sum_mul, Finset.mul_sum, map_sum]
    _ = LinearMap.trace ℂ Z (T * Q) := by
        rw [Finset.sum_eq_zero hzero, zero_add, hQc]
end SlopeTestRemainingChoices
section Aux2
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem mem_eigIn (W : Submodule ℂ H) (A : H →L[ℂ] H) (x : ℝ) (v : H) :
    v ∈ eigIn W A x ↔ v ∈ W ∧ A v = (x : ℂ) • v := by
  simp [eigIn, Module.End.mem_eigenspace_iff]
private theorem proj_comm (W : Submodule ℂ H) [W.HasOrthogonalProjection] (B : H →L[ℂ] H)
    (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hW : ∀ w ∈ W, B w ∈ W) (x : H) :
    W.starProjection (B x) = B (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hW _ (by simp)) fun w hw => ?_
  rw [← map_sub, hB]
  exact Submodule.starProjection_inner_eq_zero _ _ (hW w hw)
private theorem inner_pow_nonneg (a : H →L[ℂ] H) (hs : ∀ x y, ⟪a x, y⟫_ℂ = ⟪x, a y⟫_ℂ)
    (hp : ∀ x, 0 ≤ RCLike.re ⟪x, a x⟫_ℂ) (k : ℕ) :
    ∀ v, 0 ≤ RCLike.re ⟪v, (a ^ k) v⟫_ℂ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro v
    simp only [pow_zero, ContinuousLinearMap.one_apply]
    rw [inner_self_eq_norm_sq]
    positivity
  | one => intro v; simpa using hp v
  | more k ih _ =>
    intro v
    have e : (a ^ (k + 2)) v = a ((a ^ k) (a v)) := by
      rw [pow_succ', pow_succ]
      rfl
    rw [e, ← hs]
    exact ih (a v)
private theorem pow_root (a : H →L[ℂ] H) (hs : ∀ x y, ⟪a x, y⟫_ℂ = ⟪x, a y⟫_ℂ)
    (hp : ∀ x, 0 ≤ RCLike.re ⟪x, a x⟫_ℂ) {y : ℝ} (hy : 0 < y) (n : ℕ) (v : H)
    (h : (a ^ (n + 1)) v = ((y : ℂ) ^ (n + 1)) • v) : a v = (y : ℂ) • v := by
  set c : H →L[ℂ] H := (y : ℂ) • 1 with hc
  have hcomm : Commute a c := (Commute.one_right a).smul_right _
  have hcp : ∀ k, c ^ k = ((y : ℂ) ^ k) • (1 : H →L[ℂ] H) := fun k => by
    rw [hc, smul_pow, one_pow]
  set w := a v - (y : ℂ) • v with hw
  have hwe : (a - c) v = w := by simp [hc, hw]
  have hg := hcomm.geom_sum₂_mul (n + 1)
  have h0 : (∑ i ∈ Finset.range (n + 1), a ^ i * c ^ (n + 1 - 1 - i)) w = 0 := by
    rw [← hwe]
    have := congrArg (fun X : H →L[ℂ] H => X v) hg
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, ContinuousLinearMap.sub_apply, h, hcp]
    simp
  have h1 : ∑ i ∈ Finset.range (n + 1), y ^ (n - i) * RCLike.re ⟪w, (a ^ i) w⟫_ℂ = 0 := by
    have h2 := congrArg (fun u => RCLike.re ⟪w, u⟫_ℂ) h0
    simp only [ContinuousLinearMap.sum_apply, inner_sum, map_sum, inner_zero_right, map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_sub_cancel, hcp, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_smul, inner_smul_right]
    rw [← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ y ^ (n - i) * RCLike.re ⟪w, (a ^ i) w⟫_ℂ :=
    fun i _ => mul_nonneg (by positivity) (inner_pow_nonneg a hs hp i w)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h1 0 (by simp)
  have h4 : ‖w‖ ^ 2 = 0 := by
    simp only [Nat.sub_zero, pow_zero, ContinuousLinearMap.one_apply] at h3
    rw [inner_self_eq_norm_sq] at h3
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact absurd h5 (by positivity)
    · exact h5
  have h5 : w = 0 := by simpa using h4
  exact sub_eq_zero.1 h5
private theorem list_prod_apply (a : H →L[ℂ] H) (v : H) (L : List (H →L[ℂ] H))
    (hL : ∀ l ∈ L, Commute l a ∧ l v = a v) : L.prod v = (a ^ L.length) v := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h1 := hL l (by simp)
    have h2 := ih fun l' hl' => hL l' (by simp [hl'])
    have h3 : Commute l (a ^ L.length) := h1.1.pow_right _
    calc (l :: L).prod v = l (L.prod v) := by simp
      _ = (l * a ^ L.length) v := by rw [h2]; rfl
      _ = (a ^ L.length * l) v := by rw [h3.eq]
      _ = (a ^ L.length) (a v) := by rw [ContinuousLinearMap.mul_apply, h1.2]
      _ = (a ^ (l :: L).length) v := by
        rw [List.length_cons, pow_succ]
        rfl
open Fin.NatCast Fin.CommRing in
private theorem cycle_const {X : Type} {m : ℕ} (f : Fin (m + 1) → X) (i₀ : Fin (m + 1))
    (h : ∀ j, j ≠ i₀ → f j = f (j + 1)) (j : Fin (m + 1)) : f j = f (i₀ + 1) := by
  have key : ∀ k : ℕ, k ≤ m → f (i₀ + 1 + (k : Fin (m + 1))) = f (i₀ + 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      have hne : i₀ + 1 + (k : Fin (m + 1)) ≠ i₀ := by
        intro he
        have h0 : ((k + 1 : ℕ) : Fin (m + 1)) = 0 := by
          have : i₀ + ((k + 1 : ℕ) : Fin (m + 1)) = i₀ + 0 := by
            calc i₀ + ((k + 1 : ℕ) : Fin (m + 1)) = i₀ + 1 + (k : Fin (m + 1)) := by
                  push_cast
                  ring
              _ = i₀ := he
              _ = i₀ + 0 := by simp
          exact add_left_cancel this
        rw [Fin.natCast_eq_zero] at h0
        have := Nat.le_of_dvd (by omega) h0
        omega
      rw [h _ hne]
      congr 1
      push_cast
      ring
  have hj := key (j - (i₀ + 1)).val (by have := (j - (i₀ + 1)).isLt; omega)
  rw [Fin.cast_val_eq_self] at hj
  rwa [add_sub_cancel] at hj
end Aux2
end UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
open UpperTheory.ConvolutionTheory.L1
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.L1.DiagOnly := by
  intro Γ G H _ _ _ _ _ _ π V m ι E A U hS y hy hfd
  have hAA : ∀ i j, Commute (A i) (A j) := fun i j =>
    ContinuousLinearMap.ext fun v => hS.A_A i j v
  have hsa : ∀ i x z, ⟪A i x, z⟫_ℂ = ⟪x, A i z⟫_ℂ := fun i x z =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_of_nonneg (hS.A_pos i))) x z
  have hpos : ∀ i x, 0 ≤ RCLike.re ⟪x, A i x⟫_ℂ := fun i x => by
    rw [inner_apply_eq_norm_sqrt_sq (hS.A_pos i) x]
    simp only [← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
    positivity
  have memZ : ∀ v, v ∈ prodEig V E A (y ^ (m + 1)) ↔ (v ∈ V ∧ E v = v) ∧
      (List.ofFn A).prod v = ((y : ℂ) ^ (m + 1)) • v := by
    intro v
    simp [prodEig, mem_eigIn]
  have memJ : ∀ v, v ∈ jointEig V E A y ↔ (v ∈ V ∧ E v = v) ∧ ∀ i, A i v = (y : ℂ) • v := by
    intro v
    simp only [jointEig, Submodule.mem_iInf, mem_eigIn]
    simp only [Complex.ofReal_one, one_smul]
    exact ⟨fun h => ⟨(h 0).1, fun i => (h i).2⟩, fun h i => ⟨h.1, h.2 i⟩⟩
  have hJZ : jointEig V E A y ≤ prodEig V E A (y ^ (m + 1)) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (memJ v).1 hv
    refine (memZ v).2 ⟨h1, ?_⟩
    have := list_prod_apply ((y : ℂ) • (1 : H →L[ℂ] H)) v (List.ofFn A) (by
      intro l hl
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
      exact ⟨(Commute.one_right _).smul_right _, by simp [h2 i]⟩)
    rw [this, List.length_ofFn, smul_pow, one_pow]
    simp
  refine ⟨hJZ, fun i₀ S hSA => ?_⟩
  generalize hZ : prodEig V E A (y ^ (m + 1)) = Z at memZ hJZ hfd ⊢
  generalize hJ : jointEig V E A y = J at memJ hJZ ⊢
  haveI : FiniteDimensional ℂ J := Submodule.finiteDimensional_of_le hJZ
  have hZinv : ∀ j, ∀ v ∈ Z, A j v ∈ Z := by
    intro j v hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := (memZ v).1 hv
    refine (memZ _).2 ⟨⟨hS.A_mem j v h1, ?_⟩, ?_⟩
    · rw [← hS.A_E, h2]
    · have hc : Commute (A j) (List.ofFn A).prod := by
        refine Commute.list_prod_right _ _ fun l hl => ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
        exact hAA j i
      calc (List.ofFn A).prod (A j v) = ((List.ofFn A).prod * A j) v := rfl
        _ = (A j * (List.ofFn A).prod) v := by rw [hc.eq]
        _ = A j ((List.ofFn A).prod v) := rfl
        _ = ((y : ℂ) ^ (m + 1)) • A j v := by rw [h3, map_smul]
  have hJinv : ∀ j, ∀ v ∈ J, A j v ∈ J := by
    intro j v hv
    rw [((memJ v).1 hv).2 j]
    exact J.smul_mem _ hv
  set T : H →L[ℂ] H := S ∘L (U : H →L[ℂ] H) with hTdef
  have hTrel : ∀ j, j ≠ i₀ → ∀ v, A j (T v) = T (A (j + 1) v) := by
    intro j hj v
    show A j (S (U v)) = S (U (A (j + 1) v))
    rw [hS.U_A, hSA j hj]
  have cmpA : ∀ j (z : Z), ((P2M_DiagOnly_cmp Z (A j) z : Z) : H) = A j z := fun j z => by
    rw [cmp_coe, Submodule.starProjection_eq_self_iff]
    exact hZinv j z z.2
  have hPJ : ∀ v, J.starProjection (Z.starProjection v) = J.starProjection v := fun v => by
    have := Submodule.starProjection_comp_starProjection_of_le hJZ
    exact congrArg (fun X : H →L[ℂ] H => X v) this
  have hZJ : ∀ v, Z.starProjection (J.starProjection v) = J.starProjection v := fun v =>
    Submodule.starProjection_eq_self_iff.2 (hJZ (by simp))
  have hsymZ : ∀ j, LinearMap.IsSymmetric (P2M_DiagOnly_cmp Z (A j)) := fun j x z => by
    rw [Submodule.coe_inner, Submodule.coe_inner, cmpA, cmpA, hsa]
  have cmpQ : ∀ z : Z, ((P2M_DiagOnly_cmp Z J.starProjection z : Z) : H) = J.starProjection z := fun z => by
    rw [cmp_coe, hZJ]
  have hQQ : P2M_DiagOnly_cmp Z J.starProjection * P2M_DiagOnly_cmp Z J.starProjection = P2M_DiagOnly_cmp Z J.starProjection := by
    ext z
    show ((P2M_DiagOnly_cmp Z J.starProjection (P2M_DiagOnly_cmp Z J.starProjection z) : Z) : H) =
      (P2M_DiagOnly_cmp Z J.starProjection z : Z)
    rw [cmpQ, cmpQ]
    exact Submodule.starProjection_eq_self_iff.2 (by simp)
  have hcut := trace_cut (Finset.univ.erase i₀) (fun j => P2M_DiagOnly_cmp Z (A j)) (fun j => P2M_DiagOnly_cmp Z (A (j + 1)))
    (P2M_DiagOnly_cmp Z T) (P2M_DiagOnly_cmp Z J.starProjection)
    (by
      intro j hj
      ext z
      have hj' := Finset.ne_of_mem_erase hj
      show ((P2M_DiagOnly_cmp Z (A j) (P2M_DiagOnly_cmp Z T z) : Z) : H) = (P2M_DiagOnly_cmp Z T (P2M_DiagOnly_cmp Z (A (j + 1)) z) : Z)
      rw [cmpA, cmp_coe, cmp_coe, cmpA, ← hTrel j hj' z,
        proj_comm Z (A j) (hsa j) (hZinv j)])
    (by
      intro j _ i _
      ext z
      show ((P2M_DiagOnly_cmp Z (A j) (P2M_DiagOnly_cmp Z (A i) z) : Z) : H) = (P2M_DiagOnly_cmp Z (A i) (P2M_DiagOnly_cmp Z (A j) z) : Z)
      rw [cmpA, cmpA, cmpA, cmpA]
      exact hS.A_A j i z)
    (by
      intro j _ i _
      ext z
      show ((P2M_DiagOnly_cmp Z (A j) (P2M_DiagOnly_cmp Z (A (i + 1)) z) : Z) : H) = (P2M_DiagOnly_cmp Z (A (i + 1)) (P2M_DiagOnly_cmp Z (A j) z) : Z)
      rw [cmpA, cmpA, cmpA, cmpA]
      exact hS.A_A j (i + 1) z)
    (by
      intro j _
      ext z
      show ((P2M_DiagOnly_cmp Z (A j) (P2M_DiagOnly_cmp Z J.starProjection z) : Z) : H) =
        (P2M_DiagOnly_cmp Z J.starProjection (P2M_DiagOnly_cmp Z (A j) z) : Z)
      rw [cmpA, cmpQ, cmpQ, cmpA, proj_comm J (A j) (hsa j) (hJinv j)])
    (fun j _ => hsymZ j) (fun j _ => hsymZ (j + 1))
    (by
      intro x z
      rw [Submodule.coe_inner, Submodule.coe_inner, cmpQ, cmpQ]
      exact Submodule.inner_starProjection_left_eq_right _ _ _)
    hQQ
    (by
      intro j _
      ext z
      show ((P2M_DiagOnly_cmp Z J.starProjection ((P2M_DiagOnly_cmp Z (A j) - P2M_DiagOnly_cmp Z (A (j + 1))) z) : Z) : H) = 0
      rw [cmpQ, LinearMap.sub_apply, Submodule.coe_sub, cmpA, cmpA, map_sub,
        proj_comm J (A j) (hsa j) (hJinv j), proj_comm J (A (j + 1)) (hsa _) (hJinv _)]
      have hm : J.starProjection (z : H) ∈ J := by simp
      rw [((memJ _).1 hm).2 j, ((memJ _).1 hm).2 (j + 1), sub_self])
    (by
      intro z hz
      have hz' : ∀ j, j ≠ i₀ → A j z = A (j + 1) z := by
        intro j hj
        have := congrArg (fun w : Z => (w : H)) (hz j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩))
        simpa only [cmpA] using this
      have hconst := cycle_const (fun j => A j (z : H)) i₀ hz'
      obtain ⟨h1, h3⟩ := (memZ z).1 z.2
      have hpow := list_prod_apply (A (i₀ + 1)) z (List.ofFn A) (by
        intro l hl
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
        exact ⟨hAA _ _, hconst i⟩)
      rw [List.length_ofFn, h3] at hpow
      have hroot := pow_root (A (i₀ + 1)) (hsa _) (hpos _) hy m z hpow.symm
      have hzJ : (z : H) ∈ J := (memJ z).2 ⟨h1, fun i => (hconst i).trans hroot⟩
      ext
      rw [cmpQ]
      exact Submodule.starProjection_eq_self_iff.2 hzJ)
  rw [trOn_fd Z T, hcut]
  have h1 : trOn J T = trOn Z (J.starProjection ∘L T ∘L J.starProjection) := by
    unfold trOn
    rw [prj_fd, prj_fd]
    congr 1
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [hZJ, hPJ]
  have h2 : P2M_DiagOnly_cmp Z (J.starProjection ∘L T ∘L J.starProjection) =
      P2M_DiagOnly_cmp Z J.starProjection * P2M_DiagOnly_cmp Z T * P2M_DiagOnly_cmp Z J.starProjection := by
    ext z
    show Z.starProjection (J.starProjection (T (J.starProjection z))) =
      ((P2M_DiagOnly_cmp Z J.starProjection (P2M_DiagOnly_cmp Z T (P2M_DiagOnly_cmp Z J.starProjection z)) : Z) : H)
    rw [cmpQ, cmp_coe, cmpQ, hPJ, hZJ]
  rw [h1, trOn_fd Z, h2, LinearMap.trace_mul_comm ℂ (P2M_DiagOnly_cmp Z J.starProjection * P2M_DiagOnly_cmp Z T),
    ← mul_assoc, hQQ, LinearMap.trace_mul_comm ℂ (P2M_DiagOnly_cmp Z T)]
end UpperTheory.ConvolutionTheory.L1
