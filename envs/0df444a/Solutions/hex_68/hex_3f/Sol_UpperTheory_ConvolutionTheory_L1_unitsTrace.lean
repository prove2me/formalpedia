-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.unitsTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:41:43.821907+00:00
-- url     : https://prove2.me/submissions/04c1b3b0-cf9b-49e5-851e-6842fce358cd

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_c0.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_UnitsTrace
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
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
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
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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
namespace UpperTheory.ConvolutionTheory.L1
section Units
variable {W : Type} [AddCommGroup W] [Module ℂ W] {m d : ℕ}
private theorem uu_same (a b c : Fin d) : uu a b * uu b c = uu a c := by
  simp [uu, Matrix.single_mul_single_same]
private theorem uu_ne {a b b' c : Fin d} (h : b ≠ b') : uu a b * uu b' c = 0 := by
  simp [uu, Matrix.single_mul_single_of_ne _ _ _ _ h]
private theorem uu_sum : ∑ a : Fin d, uu a a = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [uu, Matrix.single_apply, Matrix.sum_apply]
  · simp [uu, Matrix.single_apply, Matrix.sum_apply, h, Matrix.one_apply]
private theorem uu_sandwich (a : Fin d) (b : Mt d) : uu a a * b * uu a a = b a a • uu a a := by
  ext i j
  simp only [uu, Matrix.single_apply, Matrix.mul_apply, Matrix.smul_apply]
  rcases eq_or_ne a i with rfl | h1 <;> rcases eq_or_ne a j with rfl | h2 <;> simp [*]
variable (r : Fin (m + 1) → (Mt d →ₐ[ℂ] Module.End ℂ W))
    (hc : ∀ i j, i ≠ j → ∀ a b, Commute (r i a) (r j b))
private theorem RR_mem (Q : Submonoid (Module.End ℂ W)) (a : Fin (m + 1) → Mt d)
    (h : ∀ i, r i (a i) ∈ Q) : RR r hc a ∈ Q := by
  unfold RR
  simp only [MonoidHom.noncommPiCoprod, MonoidHom.coe_mk, OneHom.coe_mk]
  exact Submonoid.noncommProd_mem _ _ _ _ (fun i _ => h i)
private theorem RM_apply (a : Fin (m + 1) → Mt d) : RM r hc a = RR r hc a := rfl
private theorem RR_shift (Ue : Module.End ℂ W)
    (hU : ∀ i a, Ue * r (i + 1) a = r i a * Ue) (a : Fin (m + 1) → Mt d) :
    Ue * RR r hc a = RR r hc (fun i => a (i + 1)) * Ue := by
  have key : ∀ s : Finset (Fin (m + 1)),
      Ue * RR r hc (fun i => if i ∈ s then a i else 1) =
        RR r hc (fun i => if i + 1 ∈ s then a (i + 1) else 1) * Ue := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun i : Fin (m + 1) => if i ∈ (∅ : Finset (Fin (m + 1))) then a i else 1) = 1 := by
        funext i; simp
      have h2 : (fun i : Fin (m + 1) => if i + 1 ∈ (∅ : Finset (Fin (m + 1))) then a (i + 1) else 1) = 1 := by
        funext i; simp
      rw [h1, h2]; simp
    | insert i s hi ih =>
      have h1 : (fun j => if j ∈ insert i s then a j else 1) =
          Pi.mulSingle i (a i) * fun j => if j ∈ s then a j else 1 := by
        funext j
        by_cases h : j = i
        · subst h; simp [hi]
        · simp [h, Finset.mem_insert]
      have h2 : (fun j => if j + 1 ∈ insert i s then a (j + 1) else 1) =
          Pi.mulSingle (i - 1) (a i) * fun j => if j + 1 ∈ s then a (j + 1) else 1 := by
        funext j
        by_cases h : j = i - 1
        · subst h; simp [hi]
        · have h' : j + 1 ≠ i := fun e => h (eq_sub_of_add_eq e)
          simp [h, h', Finset.mem_insert]
      have h3 := hU (i - 1) (a i)
      rw [sub_add_cancel] at h3
      rw [h1, h2, map_mul, map_mul, RR_single, RR_single, ← mul_assoc, h3, mul_assoc, ih, mul_assoc]
  simpa using key Finset.univ
private theorem FF_sum : ∑ p : Fin (m + 1) → Fin d, FF r hc p = 1 := by
  have h := (RM r hc).map_sum (fun (_ : Fin (m + 1)) (a : Fin d) => uu a a)
  simp only [uu_sum, RM_apply] at h
  have h1 : (fun _ : Fin (m + 1) => (1 : Mt d)) = 1 := rfl
  rw [h1, map_one] at h
  exact h.symm
private theorem FF_idem (p : Fin (m + 1) → Fin d) : FF r hc p * FF r hc p = FF r hc p := by
  unfold FF
  rw [← map_mul]
  congr 1
  funext i
  simp [uu_same]
private theorem FF_right (p : Fin (m + 1) → Fin d) (j : Fin (m + 1)) :
    FF r hc p * r j (uu (p j) (p j)) = FF r hc p := by
  unfold FF
  rw [← RR_single r hc j, ← map_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp [uu_same]
  · simp [h]
private theorem FF_left (p : Fin (m + 1) → Fin d) (j : Fin (m + 1)) :
    r j (uu (p j) (p j)) * FF r hc p = FF r hc p := by
  unfold FF
  rw [← RR_single r hc j, ← map_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp [uu_same]
  · simp [h]
open Fin.NatCast Fin.CommRing in
private theorem const_of {α : Type} (i₀ : Fin (m + 1)) (p : Fin (m + 1) → α)
    (h : ∀ j, j ≠ i₀ → p j = p (j + 1)) (i : Fin (m + 1)) : p i = p i₀ := by
  have key : ∀ k : ℕ, k ≤ m → p (i₀ + 1 + (k : Fin (m + 1))) = p (i₀ + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hne : i₀ + 1 + (k : Fin (m + 1)) ≠ i₀ := by
        intro e
        have h0 : ((k + 1 : ℕ) : Fin (m + 1)) = 0 := by
          have : i₀ + ((k + 1 : ℕ) : Fin (m + 1)) = i₀ + 0 := by
            push_cast
            rw [add_zero]
            calc i₀ + ((k : Fin (m + 1)) + 1) = i₀ + 1 + (k : Fin (m + 1)) := by ring
              _ = i₀ := e
          exact add_left_cancel this
        rw [Fin.natCast_eq_zero] at h0
        have := Nat.le_of_dvd (by omega) h0
        omega
      rw [← ih (by omega), h _ hne]
      congr 1
      push_cast
      ring
  have h1 := key ((i - i₀ - 1 : Fin (m + 1)).val) (by have := (i - i₀ - 1 : Fin (m + 1)).isLt; omega)
  have h2 := key m le_rfl
  have e1 : i₀ + 1 + (((i - i₀ - 1 : Fin (m + 1)).val : ℕ) : Fin (m + 1)) = i := by
    rw [Fin.cast_val_eq_self]
    ring
  have e2 : i₀ + 1 + (m : Fin (m + 1)) = i₀ := by
    have : ((m + 1 : ℕ) : Fin (m + 1)) = 0 := Fin.natCast_self _
    push_cast at this
    calc i₀ + 1 + (m : Fin (m + 1)) = i₀ + ((m : Fin (m + 1)) + 1) := by ring
      _ = i₀ := by rw [this, add_zero]
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
private theorem tr_nonconst [FiniteDimensional ℂ W] (Ue : Module.End ℂ W)
    (hU : ∀ i a, Ue * r (i + 1) a = r i a * Ue) (S : Module.End ℂ W) (j : Fin (m + 1))
    (hS : ∀ a, Commute S (r j a)) (p : Fin (m + 1) → Fin d) (hne : p j ≠ p (j + 1)) :
    LinearMap.trace ℂ W (FF r hc p * (S * Ue)) = 0 := by
  set q : Fin (m + 1) → Fin d := fun i => p (i + 1) with hq
  have hUF : Ue * FF r hc p = FF r hc q * Ue := RR_shift r hc Ue hU _
  have hz : FF r hc p * S * FF r hc q = 0 := by
    have h1 : FF r hc p * S * FF r hc q =
        FF r hc p * (r j (uu (p j) (p j)) * S * r j (uu (q j) (q j))) * FF r hc q := by
      calc FF r hc p * S * FF r hc q
          = (FF r hc p * r j (uu (p j) (p j))) * S * (r j (uu (q j) (q j)) * FF r hc q) := by
            rw [FF_right, FF_left]
        _ = _ := by simp only [mul_assoc]
    have h2 : r j (uu (p j) (p j)) * S * r j (uu (q j) (q j)) = 0 := by
      rw [← (hS _).eq, mul_assoc, ← map_mul, uu_ne hne, map_zero, mul_zero]
    rw [h1, h2, mul_zero, zero_mul]
  calc LinearMap.trace ℂ W (FF r hc p * (S * Ue))
      = LinearMap.trace ℂ W (FF r hc p * (FF r hc p * (S * Ue))) := by
        rw [← mul_assoc (FF r hc p) (FF r hc p), FF_idem]
    _ = LinearMap.trace ℂ W (FF r hc p * (S * Ue) * FF r hc p) := by
        rw [LinearMap.trace_mul_comm]
    _ = LinearMap.trace ℂ W (FF r hc p * S * (Ue * FF r hc p)) := by
        simp only [mul_assoc]
    _ = 0 := by
        rw [hUF, ← mul_assoc, hz, zero_mul, map_zero]
private theorem tr_fib [FiniteDimensional ℂ W] (i₀ : Fin (m + 1)) (S : Module.End ℂ W)
    (hS : ∀ j, j ≠ i₀ → ∀ a, Commute S (r j a)) (p : Fin (m + 1) → Fin d) :
    LinearMap.trace ℂ W (FF r hc p * S) =
      LinearMap.trace ℂ W (FF r hc (fun _ => p i₀) * S) := by
  set X := RR r hc (fun j => if j = i₀ then 1 else uu (p i₀) (p j)) with hX
  set Y := RR r hc (fun j => if j = i₀ then 1 else uu (p j) (p i₀)) with hY
  have h1 : X * FF r hc p * Y = FF r hc (fun _ => p i₀) := by
    unfold FF
    rw [hX, hY, ← map_mul, ← map_mul]
    congr 1
    funext j
    by_cases h : j = i₀
    · subst h; simp
    · simp [h, uu_same]
  have h2 : FF r hc p * (Y * X) = FF r hc p := by
    unfold FF
    rw [hX, hY, ← map_mul, ← map_mul]
    congr 1
    funext j
    by_cases h : j = i₀
    · subst h; simp
    · simp only [Pi.mul_apply, h, if_false]
      rw [uu_same, uu_same]
  have h3 : Commute S X := by
    have : X ∈ Submonoid.centralizer ({S} : Set (Module.End ℂ W)) := by
      refine RR_mem r hc _ _ (fun j => ?_)
      rw [Submonoid.mem_centralizer_iff]
      rintro g rfl
      by_cases h : j = i₀
      · simp [h]
      · simpa [h] using (hS j h _).eq
    exact (Submonoid.mem_centralizer_iff.1 this S rfl)
  calc LinearMap.trace ℂ W (FF r hc p * S)
      = LinearMap.trace ℂ W (FF r hc p * (Y * X) * S) := by rw [h2]
    _ = LinearMap.trace ℂ W (FF r hc p * Y * S * X) := by
        rw [mul_assoc (FF r hc p * Y) S X, h3.eq]; simp only [mul_assoc]
    _ = LinearMap.trace ℂ W (X * (FF r hc p * Y * S)) := by rw [LinearMap.trace_mul_comm]
    _ = LinearMap.trace ℂ W (FF r hc (fun _ => p i₀) * S) := by
        rw [← h1]; simp only [mul_assoc]
private theorem sum_fib {β : Type} [AddCommMonoid β] (i₀ : Fin (m + 1)) (g : Fin d → β) :
    ∑ p : Fin (m + 1) → Fin d, g (p i₀) = (d ^ m) • ∑ a, g a := by
  rw [← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Fin d) i₀) (fun x => g x.1)
    (fun p => g (p i₀)) (fun x => by simp)]
  rw [Fintype.sum_prod_type]
  simp [Finset.smul_sum]
private theorem FF_conj (p : Fin (m + 1) → Fin d) (o : Fin d) :
    FF r hc p = RR r hc (fun i => uu (p i) o) * FF r hc (fun _ => o) * RR r hc (fun i => uu o (p i)) := by
  unfold FF
  rw [← map_mul, ← map_mul]
  congr 1
  funext i
  simp [uu_same]
private theorem exists_scalar [FiniteDimensional ℂ W] [Nontrivial W] (o : Fin d)
    (hirr : ∀ P : Submodule ℂ W, (∀ i a, ∀ w ∈ P, r i a w ∈ P) → P = ⊥ ∨ P = ⊤)
    (U : W ≃ₗ[ℂ] W)
    (hU : ∀ i a, ((U : W →ₗ[ℂ] W) : Module.End ℂ W) * r (i + 1) a = r i a * (U : W →ₗ[ℂ] W)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ((U : W →ₗ[ℂ] W) : Module.End ℂ W) * FF r hc (fun _ => o) =
      μ • FF r hc (fun _ => o) := by
  set f : Module.End ℂ W := FF r hc (fun _ => o) with hf
  set Ue : Module.End ℂ W := (U : W →ₗ[ℂ] W) with hUe
  have hf0 : f ≠ 0 := by
    intro h0
    have h1 : (1 : Module.End ℂ W) = 0 := by
      rw [← FF_sum r hc]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rw [FF_conj r hc p o, ← hf, h0]
      simp
    exact one_ne_zero h1
  have hidem : f * f = f := FF_idem r hc _
  have hcomm : Ue * f = f * Ue := RR_shift r hc Ue hU _
  have hinv : ∀ x ∈ LinearMap.range f, Ue x ∈ LinearMap.range f := by
    rintro _ ⟨y, rfl⟩
    refine ⟨Ue y, ?_⟩
    exact (LinearMap.congr_fun hcomm y).symm
  haveI : Nontrivial (LinearMap.range f) :=
    (Submodule.nontrivial_iff_ne_bot).2 (fun h => hf0 (LinearMap.range_eq_bot.1 h))
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Ue.restrict hinv)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 : Ue (v : W) = μ • (v : W) := by
    have := congrArg Subtype.val hv.apply_eq_smul
    simpa using this
  have hw0 : (v : W) ≠ 0 := by
    have := hv.2
    simpa using this
  have hfw : f (v : W) = v := by
    obtain ⟨y, hy⟩ := v.2
    rw [← hy]
    exact LinearMap.congr_fun hidem y
  set w : W := (v : W) with hw
  let P : Submodule ℂ W := Submodule.span ℂ (Set.range fun b : Fin (m + 1) → Mt d => RR r hc b w)
  have hP : P = ⊤ := by
    have hinvP : ∀ i a, ∀ x ∈ P, r i a x ∈ P := by
      intro i a x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨b, rfl⟩ := h
        exact Submodule.subset_span ⟨Pi.mulSingle i a * b, by
          change RR r hc (Pi.mulSingle i a * b) w = r i a (RR r hc b w)
          rw [map_mul, RR_single]
          rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact P.smul_mem c hx
    rcases hirr P hinvP with h | h
    · exfalso
      have hwP : w ∈ P := Submodule.subset_span ⟨1, by simp⟩
      rw [h] at hwP
      exact hw0 (by simpa using hwP)
    · exact h
  have hall : ∀ x, Ue (f x) = μ • f x := by
    have hle : P ≤ LinearMap.ker (Ue * f - μ • f) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, rfl⟩
      have h1 : f * RR r hc b * f = (∏ i, b i o o) • f := by
        have h := (RM r hc).map_smul_univ (fun i => b i o o) (fun _ => uu o o)
        simp only [RM_apply] at h
        rw [hf]
        unfold FF
        rw [← h, ← map_mul, ← map_mul]
        congr 1
        funext i
        exact uu_sandwich o (b i)
      have h2 : f (RR r hc b w) = (∏ i, b i o o) • w := by
        have h := LinearMap.congr_fun h1 w
        simpa [Module.End.mul_apply, hfw] using h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, h2, map_smul, hv1]
      rw [smul_comm, sub_self]
    intro x
    have hx : x ∈ P := hP ▸ Submodule.mem_top
    have h := hle hx
    simpa [sub_eq_zero, Module.End.mul_apply] using h
  refine ⟨μ, ?_, LinearMap.ext hall⟩
  rintro rfl
  rw [zero_smul] at hv1
  exact hw0 (U.injective (by simpa [hUe] using hv1))
include hc in
private theorem core [FiniteDimensional ℂ W] [Nontrivial W] (o : Fin d)
    (hirr : ∀ P : Submodule ℂ W, (∀ i a, ∀ w ∈ P, r i a w ∈ P) → P = ⊥ ∨ P = ⊤)
    (U : W ≃ₗ[ℂ] W) (hU : ∀ i a w, U (r (i + 1) a w) = r i a (U w)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (i₀ : Fin (m + 1)) (S : Module.End ℂ W),
      (∀ j, j ≠ i₀ → ∀ a, Commute S (r j a)) →
      LinearMap.trace ℂ W (S ∘ₗ (U : W →ₗ[ℂ] W)) = c * LinearMap.trace ℂ W S := by
  set Ue : Module.End ℂ W := (U : W →ₗ[ℂ] W) with hUe
  have hU' : ∀ i a, Ue * r (i + 1) a = r i a * Ue := fun i a => LinearMap.ext (fun w => hU i a w)
  obtain ⟨μ, hμ0, hμ⟩ := exists_scalar r hc o hirr U hU'
  have hd : (d : ℂ) ≠ 0 := by
    have := o.pos
    exact_mod_cast this.ne'
  have hF : ∀ a : Fin d, Ue * FF r hc (fun _ => a) = μ • FF r hc (fun _ => a) := by
    intro a
    have h2 : Ue * RR r hc (fun _ => uu a o) = RR r hc (fun _ => uu a o) * Ue :=
      RR_shift r hc Ue hU' _
    rw [FF_conj r hc (fun _ => a) o, ← mul_assoc, ← mul_assoc, h2, mul_assoc _ Ue, hμ]
    simp only [mul_smul_comm, smul_mul_assoc]
  refine ⟨μ / (d : ℂ) ^ m, div_ne_zero hμ0 (pow_ne_zero _ hd), fun i₀ S hS => ?_⟩
  have hone : ∀ T : Module.End ℂ W, LinearMap.trace ℂ W T =
      ∑ p : Fin (m + 1) → Fin d, LinearMap.trace ℂ W (FF r hc p * T) := by
    intro T
    rw [← map_sum, ← Finset.sum_mul, FF_sum, one_mul]
  have h1 : LinearMap.trace ℂ W (S * Ue) =
      ∑ a : Fin d, LinearMap.trace ℂ W (FF r hc (fun _ => a) * (S * Ue)) := by
    rw [hone (S * Ue)]
    have hinj : Function.Injective (fun (a : Fin d) (_ : Fin (m + 1)) => a) :=
      fun a b h => congrFun h 0
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun (a : Fin d) (_ : Fin (m + 1)) => a)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    intro p _ hp
    by_contra hne
    apply hp
    have hcst : ∀ j, j ≠ i₀ → p j = p (j + 1) := by
      intro j hj
      by_contra hpj
      exact hne (tr_nonconst r hc Ue hU' S j (hS j hj) p hpj)
    refine Finset.mem_image.2 ⟨p i₀, Finset.mem_univ _, ?_⟩
    funext i
    exact (const_of i₀ p hcst i).symm
  have h2 : LinearMap.trace ℂ W S =
      (d : ℂ) ^ m * ∑ a : Fin d, LinearMap.trace ℂ W (FF r hc (fun _ => a) * S) := by
    rw [hone S, Finset.sum_congr rfl (fun p _ => tr_fib r hc i₀ S hS p),
      sum_fib i₀ (fun a => LinearMap.trace ℂ W (FF r hc (fun _ => a) * S))]
    simp [nsmul_eq_mul]
  have h3 : ∀ a : Fin d, LinearMap.trace ℂ W (FF r hc (fun _ => a) * (S * Ue)) =
      μ * LinearMap.trace ℂ W (FF r hc (fun _ => a) * S) := by
    intro a
    calc LinearMap.trace ℂ W (FF r hc (fun _ => a) * (S * Ue))
        = LinearMap.trace ℂ W (FF r hc (fun _ => a) * S * Ue) := by rw [mul_assoc]
      _ = LinearMap.trace ℂ W (Ue * (FF r hc (fun _ => a) * S)) := LinearMap.trace_mul_comm _ _ _
      _ = LinearMap.trace ℂ W (Ue * FF r hc (fun _ => a) * S) := by rw [mul_assoc]
      _ = _ := by rw [hF, smul_mul_assoc, map_smul, smul_eq_mul]
  change LinearMap.trace ℂ W (S * Ue) = _
  rw [h1, h2, Finset.sum_congr rfl (fun a _ => h3 a), ← Finset.mul_sum]
  field_simp
end Units
end UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.L1.UnitsTrace := by
  intro W _ _ _ m d r hc hirr U hU
  rcases subsingleton_or_nontrivial W with hW | hW
  · refine ⟨1, one_ne_zero, fun i₀ S _ => ?_⟩
    have h0 : S = 0 := LinearMap.ext (fun x => Subsingleton.elim _ _)
    have h1 : S ∘ₗ (U : W →ₗ[ℂ] W) = 0 := LinearMap.ext (fun x => Subsingleton.elim _ _)
    rw [h1, h0]
    simp
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · exfalso
        have h1 : (1 : Module.End ℂ W) = 0 := by
          have e1 := map_one (r 0)
          have e2 := map_zero (r 0)
          rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0] at e1
          rw [← e1, e2]
        exact one_ne_zero h1
      · exact h
    exact core r hc ⟨0, hd⟩ hirr U hU
end UpperTheory.ConvolutionTheory.L1
