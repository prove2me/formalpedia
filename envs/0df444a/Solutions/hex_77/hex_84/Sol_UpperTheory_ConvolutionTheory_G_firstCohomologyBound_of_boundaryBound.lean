-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.G.firstCohomologyBound_of_boundaryBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:33.269369+00:00
-- url     : https://prove2.me/submissions/6b153e65-8293-46e8-8f8e-76f532030155

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_97.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
import Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
import Definitions.hex_a6.hex_92.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_FirstCohomologyBoundOfBoundaryBound
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow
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
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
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
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_45.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_map_injective
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_d2.hex_ca.Thm_GroundTheory_Global_SemiLocal_algebraMap_completion_eq
import Theorems.hex_aa.hex_db.Thm_GroundTheory_Global_SemiLocal_galEquiv_apply
import Theorems.hex_73.hex_9b.Thm_GroundTheory_Global_SemiLocal_piGal_apply
import Theorems.hex_58.hex_4e.Thm_GroundTheory_Global_SemiLocal_tensorEquiv_map_gal
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_9e.hex_91.Thm_GroundTheory_Global_SemiLocal_valued_completionMap
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow
import Theorems.hex_06.hex_ad.Thm_UpperTheory_ConvolutionTheory_D_galExt
import Theorems.hex_1e.hex_95.Thm_UpperTheory_ConvolutionTheory_D_galField
import Theorems.hex_b9.hex_c2.Thm_UpperTheory_ConvolutionTheory_D_nmCent
import Theorems.hex_97.hex_2f.Thm_UpperTheory_ConvolutionTheory_D_nmInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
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
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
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
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


section
open PositivityTheory.Rg.Tf.Geo
open Polynomial NumberField IsDedekindDomain UpperTheory.ConvolutionTheory.D
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.G
section Abstract
variable {n : ℕ}
private theorem intGL_iff {R : Type} [CommRing R] (S : Subring R) (g : GL (Fin n) R) :
    IntGL S g ↔ ∃ u : GL (Fin n) S, Matrix.GeneralLinearGroup.map S.subtype u = g := by
  constructor
  · rintro ⟨h1, h2⟩
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨g i j, h1 i j⟩
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨(g⁻¹ : GL (Fin n) R) i j, h2 i j⟩
    have hinj : Function.Injective (RingHom.mapMatrix (m := Fin n) S.subtype) :=
      fun M N h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
    have hA : RingHom.mapMatrix S.subtype A = (g : Matrix (Fin n) (Fin n) R) := rfl
    have hB : RingHom.mapMatrix S.subtype B = ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := rfl
    exact ⟨⟨A, B, hinj (by rw [map_mul, map_one, hA, hB, Units.mul_inv]),
      hinj (by rw [map_mul, map_one, hA, hB, Units.inv_mul])⟩, Units.ext hA⟩
  · rintro ⟨u, rfl⟩
    refine ⟨fun i j => (u i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact ((u⁻¹ : GL (Fin n) S) i j).2
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
private theorem isGal_equiv {R' : Type} [CommRing R'] [Algebra k R'] (e : R ≃ₐ[k] R') {σ : R ≃ₐ[k] R} {q : ℕ}
    (h : IsGal σ q) : IsGal (e.symm.trans (σ.trans e)) q := by
  have hp : ∀ (j : ℕ) x, ((e.symm.trans (σ.trans e)) ^ j) (e x) = e ((σ ^ j) x) := by
    intro j x
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; simp
  obtain ⟨s, x, y, hxy⟩ := h.sep
  refine ⟨h.pos, AlgEquiv.ext fun z => ?_, fun a b hab => h.inj (e.injective (by rw [e.commutes, e.commutes, hab])),
    fun z hz => ?_, s, fun i => e (x i), fun i => e (y i), fun j hj => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [hp, h.pow]; rfl
  · obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨c, rfl⟩ := h.fix z (e.injective (by simpa using hz))
    exact ⟨c, (e.commutes c).symm⟩
  · simp only [hp, ← map_mul, ← map_sum, hxy j hj]
    split_ifs <;> simp
private theorem abstract_hilbert90 (σ : R ≃ₐ[k] R) (q : ℕ) (hσ : IsGal σ q) (O : Subring k) [IsLocalRing O] (S : Subring R)
    (hOS : ∀ x, algebraMap k R x ∈ S ↔ x ∈ O) (hS : ∀ r ∈ S, σ r ∈ S)
    (hsep : ∃ (s : ℕ) (x y : Fin s → R), (∀ i, x i ∈ S ∧ y i ∈ S) ∧
      ∀ j < q, ∑ i, x i * (σ ^ j) (y i) = if j = 0 then 1 else 0)
    (a : GL (Fin n) R) (γ : GL (Fin n) k) (ha : IntGL S a) (hγ : IntGL O γ)
    (hs : ∃ u w : k[X], u ∈ lifts O.subtype ∧ w ∈ lifts O.subtype ∧ u * cp γ + w * derivative (cp γ) = 1)
    (hN : nm σ q a = up R γ) (x : GL (Fin n) R) :
    IntGL S (sgConj σ x a) ↔ ∃ t : GL (Fin n) k, t * γ = γ * t ∧ ∃ y, IntGL S y ∧ x = up R t * y := by
  have hpow : ∀ (m : ℕ), ∀ r ∈ S, (σ ^ m) r ∈ S := by
    intro m r hr
    induction m with
    | zero => exact hr
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply]; exact hS _ ih
  have hinv : ∀ r ∈ S, σ.symm r ∈ S := by
    intro r hr
    have h1 : σ ^ (q - 1) * σ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hσ.pos, hσ.pow]
    have h2 : σ.symm r = (σ ^ (q - 1)) r := by
      rw [eq_inv_of_mul_eq_one_left h1]; rfl
    rw [h2]; exact hpow _ _ hr
  letI : Algebra O S := (((algebraMap k R).comp O.subtype).codRestrict S fun c => (hOS _).2 c.2).toAlgebra
  have hji : ∀ c : O, S.subtype (algebraMap O S c) = algebraMap k R (O.subtype c) := fun _ => rfl
  let s : S ≃ₐ[O] S :=
    { toFun := fun r => ⟨σ r, hS _ r.2⟩
      invFun := fun r => ⟨σ.symm r, hinv _ r.2⟩
      left_inv := fun r => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun r => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun r r' => Subtype.ext (map_mul σ _ _)
      map_add' := fun r r' => Subtype.ext (map_add σ _ _)
      commutes' := fun c => Subtype.ext (σ.commutes _) }
  have hjs : ∀ r, S.subtype (s r) = σ (S.subtype r) := fun _ => rfl
  have hjp : ∀ (m : ℕ) r, S.subtype ((s ^ m) r) = (σ ^ m) (S.subtype r) := by
    intro m r
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hjs, ih]
  have hj := S.subtype_injective
  have hsG : IsGal s q := by
    obtain ⟨m, x, y, hm, hxy⟩ := hsep
    refine ⟨hσ.pos, AlgEquiv.ext fun r => hj (by rw [hjp, hσ.pow]; rfl),
      fun c c' h => Subtype.ext (hσ.inj (congrArg S.subtype h)), fun r hr => ?_,
      m, fun i => ⟨x i, (hm i).1⟩, fun i => ⟨y i, (hm i).2⟩, fun j hj' => hj ?_⟩
    · obtain ⟨c, hc⟩ := hσ.fix r (congrArg S.subtype hr)
      exact ⟨⟨c, (hOS c).1 (hc ▸ r.2)⟩, Subtype.ext hc⟩
    · simp only [map_sum, map_mul, hjp]
      refine (hxy j hj').trans ?_
      split_ifs <;> simp
  obtain ⟨a, rfl⟩ := (intGL_iff S a).1 ha
  obtain ⟨γ, rfl⟩ := (intGL_iff O γ).1 hγ
  have hcp : cp (Matrix.GeneralLinearGroup.map O.subtype γ) = (cp γ).map O.subtype := by
    unfold cp
    rw [← Matrix.charpoly_map]
    rfl
  obtain ⟨u, w, hu, hw, huw⟩ := hs
  have hsep0 : (cp γ).Separable := by
    obtain ⟨u, rfl⟩ := (mem_lifts _).1 hu
    obtain ⟨w, rfl⟩ := (mem_lifts _).1 hw
    refine ⟨u, w, map_injective _ O.subtype_injective ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, ← hcp, huw, Polynomial.map_one]
  have hsg : ∀ (m : ℕ) (g : GL (Fin n) S), Matrix.GeneralLinearGroup.map S.subtype (sg (s ^ m) g) =
      sg (σ ^ m) (Matrix.GeneralLinearGroup.map S.subtype g) := fun m g => by
    ext a b
    exact hjp m _
  have hN0 : nm s q a = up S γ := by
    have h1 : Matrix.GeneralLinearGroup.map S.subtype (nm s q a) = Matrix.GeneralLinearGroup.map S.subtype (up S γ) := by
      refine Eq.trans ?_ (hN.trans (by ext; rfl))
      unfold nm
      rw [map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun m _ => hsg m a
    ext b c
    exact congrArg (fun g : GL (Fin n) R => g b c) h1
  constructor
  · intro h
    obtain ⟨a', ha'⟩ := (intGL_iff S _).1 h
    obtain ⟨t, u, ht, hx⟩ := nmInt O S k R O.subtype S.subtype s σ q hsG hσ hj hjs hji n a a' γ hsep0 hN0 x ha'.symm
    exact ⟨t, ht, _, (intGL_iff S _).2 ⟨u, rfl⟩, hx⟩
  · rintro ⟨t, ht, y, hy, rfl⟩
    obtain ⟨y, rfl⟩ := (intGL_iff S y).1 hy
    have h1 := (nmCent k R σ q hσ n _ _ ⟨u, w, huw⟩ hN (up R t)).2 ⟨t, ht, rfl⟩
    refine (intGL_iff S _).2 ⟨sgConj s y a, ?_⟩
    have h2 := hsg 1 y
    rw [pow_one, pow_one] at h2
    rw [sgConj] at h1
    rw [sgConj, sgConj, map_mul, map_mul, map_inv, h2, map_mul, mul_inv_rev]
    conv_lhs => rw [← h1]
    group
end Abstract
section Concrete
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.Tf.Loc ValuativeRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem mem_O {w : HeightOneSpectrum (𝓞 E)} (x : w.adicCompletion E) :
    x ∈ 𝒪[w.adicCompletion E] ↔ Valued.v x ≤ 1 := by
  have h : valuation (w.adicCompletion E) x ≤ valuation (w.adicCompletion E) 1 ↔
      Valued.v x ≤ Valued.v (1 : w.adicCompletion E) := by
    rw [← Valuation.Compatible.vle_iff_le]
    exact Iff.rfl
  change valuation _ x ≤ 1 ↔ _
  simpa using h
omit [NumberField F] in
private theorem galHom_mem (σ : E ≃ₐ[F] E) (w w' : HeightOneSpectrum (𝓞 E)) (h : w' = σ • w)
    (y : w.adicCompletion E) (hy : y ∈ 𝒪[w.adicCompletion E]) : galHom σ w w' h y ∈ 𝒪[w'.adicCompletion E] := by
  have h1 : ‖galHom σ w w' h y‖ = ‖y‖ := by
    have := (HeightOneSpectrum.denseRange_algebraMap E w).equalizer
      (continuous_norm.comp (continuous_galHom σ w w' h)) continuous_norm
      (funext fun x ↦ by
        subst h
        simp only [Function.comp_apply, galHom_algebraMap, norm_algebraMap_smul])
    exact congrFun this y
  rw [mem_O, ← Valued.toNormedField.norm_le_one_iff] at hy ⊢
  exact h1.trans_le hy
private theorem mem_intOver {v : HeightOneSpectrum (𝓞 F)} (y : CompletionsOver E v) :
    y ∈ intOver E v ↔ ∀ w, y w ∈ 𝒪[w.1.adicCompletion E] := by
  simp [intOver, Subring.mem_iInf]
private theorem mem_unitSet {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} (g : GL (Fin n) (CompletionsOver E v)) :
    g ∈ unitSet E n v ↔ IntGL (intOver E v) g := by
  simp only [unitSet, Set.mem_setOf_eq, GLnLocal.mem_integralGL_iff, IntGL, mem_intOver, ← map_inv]
  exact ⟨fun h => ⟨fun i j w => (h w).1 i j, fun i j w => (h w).2 i j⟩,
    fun h w => ⟨fun i j => h.1 i j w, fun i j => h.2 i j w⟩⟩
private theorem sigLoc_eq_piGal (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (y : CompletionsOver E v) :
    sigLoc σ v y = piGal v σ y := by
  obtain ⟨x, rfl⟩ := (tensorEquiv E v).surjective y
  rw [← tensorEquiv_map_gal, sigLoc, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl
private theorem sigLoc_algebraMap (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (x : E) :
    sigLoc σ v (algebraMap E _ x) = algebraMap E _ (σ x) := by
  rw [← tensorEquiv_one_tmul, ← tensorEquiv_one_tmul, sigLoc, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl
private theorem sigLoc_pow (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (x : E) :
    (sigLoc σ v ^ m) (algebraMap E _ x) = algebraMap E _ ((σ ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, sigLoc_algebraMap]
private theorem galFin_eq (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) :
    galFin σ v = (sigLoc σ v : CompletionsOver E v →+* CompletionsOver E v) := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (tensorEquiv' E v).surjective y
  have h : galFin σ v (tensorEquiv' E v x) =
      tensorEquiv' E v (Algebra.TensorProduct.map (σ : E →ₐ[F] E) (AlgHom.id F _) x) := by
    simp [galFin, galOf]
  rw [h]
  clear h
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, tensorEquiv'_tmul, tensorEquiv'_tmul, map_mul]
    congr 1
    · exact (sigLoc_algebraMap σ v a).symm
    · exact ((sigLoc σ v).commutes b).symm
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]
private theorem ev_elt (t : F) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
    algebraMap F (v.adicCompletion F) t ∈ 𝒪[v.adicCompletion F] := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) t).subset fun v hv => ?_
  by_contra h
  refine hv ((mem_O _).2 ?_)
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t).trans_le (not_lt.1 h)
private theorem ev_poly (p : F[X]) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
    p.map (algebraMap F (v.adicCompletion F)) ∈ lifts (𝒪[v.adicCompletion F]).subtype := by
  filter_upwards [(Filter.eventually_all_finset p.support).2 fun i _ => ev_elt (p.coeff i)] with v hv
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [coeff_map]
  by_cases hi : i ∈ p.support
  · exact ⟨⟨_, hv i hi⟩, rfl⟩
  · rw [notMem_support_iff.1 hi]
    exact ⟨0, by simp⟩
private theorem ev_over (t : E) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
    algebraMap E (CompletionsOver E v) t ∈ intOver E v := by
  refine ((Filter.eventually_cofinite.1 (ev_elt t)).image (below F)).subset fun v hv => ?_
  rw [Set.mem_compl_iff, Set.mem_setOf_eq, mem_intOver, not_forall] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w.1, hw, (below_eq_iff _ _).2 w.2⟩
private theorem alg_mem {v : HeightOneSpectrum (𝓞 F)}
    (hinj : Function.Injective (algebraMap (v.adicCompletion F) (CompletionsOver E v))) (c : v.adicCompletion F) :
    algebraMap _ (CompletionsOver E v) c ∈ intOver E v ↔ c ∈ 𝒪[v.adicCompletion F] := by
  have hv : ∀ w : PlacesOver E v, algebraMap _ (CompletionsOver E v) c w ∈ 𝒪[w.1.adicCompletion E] ↔
      c ∈ 𝒪[v.adicCompletion F] := fun w => by
    rw [mem_O, mem_O, Pi.algebraMap_apply, algebraMap_completion_eq, valued_completionMap,
      pow_le_one_iff (Ideal.ramificationIdx_pos w.1.asIdeal (𝓞 F)).ne']
  rw [mem_intOver]
  refine ⟨fun h => ?_, fun h w => (hv w).2 h⟩
  rcases isEmpty_or_nonempty (PlacesOver E v) with h0 | ⟨⟨w⟩⟩
  · exact absurd (hinj (Subsingleton.elim _ _)) (zero_ne_one (α := v.adicCompletion F))
  · exact (hv w).1 (h w)
private theorem sigLoc_mem (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) :
    ∀ r ∈ intOver E v, sigLoc σ v r ∈ intOver E v := by
  intro r hr
  rw [mem_intOver] at hr ⊢
  intro w
  rw [sigLoc_eq_piGal, piGal_apply, galEquiv_apply]
  exact galHom_mem _ _ _ _ _ (hr _)
private theorem nm_loc (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (δ : GL (Fin n) E) (γ : GL (Fin n) F)
    (hN : normGL σ δ = incl γ) :
    nm (sigLoc σ v) (Module.finrank F E) (mapGL n (algebraMap E (CompletionsOver E v)) δ) =
      up (CompletionsOver E v) (mapGL n (algebraMap F (v.adicCompletion F)) γ) := by
  have h := congrArg (mapGL n (algebraMap E (CompletionsOver E v))) hN
  rw [normGL, twNorm, map_list_prod, List.map_map] at h
  refine Eq.trans ?_ (h.trans ?_)
  · unfold nm
    refine congrArg List.prod (List.map_congr_left fun m _ => ?_)
    rw [Function.comp_apply, ← sigmaGL_pow]
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact sigLoc_pow σ v m _
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact (IsScalarTower.algebraMap_apply F E (CompletionsOver E v) _).symm.trans
      (IsScalarTower.algebraMap_apply F (v.adicCompletion F) (CompletionsOver E v) _)
private theorem cp_map {S R : Type} [CommRing S] [CommRing R] {n : ℕ} (j : S →+* R) (g : GL (Fin n) S) :
    cp (mapGL n j g) = (g : Matrix (Fin n) (Fin n) S).charpoly.map j := by
  unfold cp
  rw [← Matrix.charpoly_map]
  rfl
private theorem intGL_map {S R : Type} [CommRing S] [CommRing R] {n : ℕ} (j : S →+* R) (T : Subring R)
    (g : GL (Fin n) S) (h : ∀ a b, j (g a b) ∈ T) (h' : ∀ a b, j ((g⁻¹ : GL (Fin n) S) a b) ∈ T) :
    IntGL T (mapGL n j g) :=
  ⟨h, by rw [← map_inv]; exact h'⟩
end Concrete
end UpperTheory.ConvolutionTheory.G
end

set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open Polynomial NumberField IsDedekindDomain UpperTheory.ConvolutionTheory.D
open scoped TensorProduct
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic GroundTheory.Automorphic.Reduction PositivityTheory.Rg.Tf.Loc ValuativeRel
namespace UpperTheory.ConvolutionTheory.G
theorem _root_.solution :
    K1 := by
  intro F E _ _ _ _ _ _ σ hgen n _ δ γ hγ hN
  have hG := galField F E σ hgen
  obtain ⟨s, x, y, hxy⟩ := hG.sep
  obtain ⟨u, w, huw⟩ := hγ
  filter_upwards [Filter.eventually_all.2 fun i => ev_over (F := F) (x i),
    Filter.eventually_all.2 fun i => ev_over (F := F) (y i),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev_over (F := F) (δ i j),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev_over (F := F) ((δ⁻¹ : GL (Fin n) E) i j),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev_elt (γ i j),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev_elt ((γ⁻¹ : GL (Fin n) F) i j),
    ev_poly u, ev_poly w] with v hx hy hδ hδ' hγ hγ' hu hw z
  have hσ : IsGal (sigLoc σ v) (Module.finrank F E) :=
    isGal_equiv (tensorEquiv E v) (galExt F E _ σ _ hG)
  have e1 : mapGL n (atFin v) (AdelicGLn.diagonal E n δ) = mapGL n (algebraMap E (CompletionsOver E v)) δ :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  have e2 : finAt v (AdelicGLn.diagonal F n γ) = mapGL n (algebraMap F (v.adicCompletion F)) γ :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  have e3 : mapGL n (galFin σ v) = sg (sigLoc σ v) := by rw [galFin_eq, sg]
  have e4 : mapGL n (incFin E v) = up (k := v.adicCompletion F) (CompletionsOver E v) := by
    rw [up]
    exact congrArg (mapGL n) (RingHom.ext fun _ => rfl)
  have key := abstract_hilbert90 (sigLoc σ v) _ hσ 𝒪[v.adicCompletion F] (intOver E v) (alg_mem hσ.inj) (sigLoc_mem σ v)
    ⟨s, fun i => algebraMap E _ (x i), fun i => algebraMap E _ (y i), fun i => ⟨hx i, hy i⟩, fun j hj => by
      simp only [sigLoc_pow, ← map_mul, ← map_sum, hxy j hj]
      split_ifs <;> simp⟩ _ _
    (intGL_map _ _ δ hδ hδ') (intGL_map _ _ γ hγ hγ') ⟨_, _, hu, hw, by
      rw [cp_map, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huw,
        Polynomial.map_one]⟩ (nm_loc σ v δ γ hN) z
  rw [sgConj] at key
  rw [e1, e2, e3, e4]
  simp only [mem_unitSet]
  exact key
end UpperTheory.ConvolutionTheory.G
