-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.G.twistedGeometricSide_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:53.944742+00:00
-- url     : https://prove2.me/submissions/081dc3ea-a8b4-4f33-9754-682b979cd1eb

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_42.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_TwistedGeometricSideUnfolding
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_60.hex_59.Thm_GroundTheory_Automorphic_RightCosetSpace_eq_of_mul_mem_fundamentalDomain
import Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure
import Theorems.hex_82.hex_b6.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_mul_of_mem
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_dc.hex_2b.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_eq_map_fundamentalDomainEquiv
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_10.hex_17.Thm_GroundTheory_Automorphic_RightCosetSpace_setIntegral_smul_set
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
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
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
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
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
import Theorems.hex_5d.hex_cf.Thm_P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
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
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace PositivityTheory.Rg.Tf.Loc
namespace UpperTheory.ConvolutionTheory.G.UnitaryOne
variable {X : Type} [Group X]
private theorem twEquiv_apply (Γ : Subgroup X) (θ : X →* X) (hθ : ∀ g ∈ Γ, θ g ∈ Γ) (g δ : Γ) (y : X) :
    y⁻¹ * (twEquiv Γ θ hθ g δ : X) * θ y = ((g : X) * y)⁻¹ * δ * θ ((g : X) * y) := by
  simp [twEquiv, mul_assoc]
private theorem out_mk (H : Subgroup X) (x : X) : ∃ h : H, Quotient.out (mk H x) = (h : X) * x := by
  have : mk H (Quotient.out (mk H x)) = mk H x := Quotient.out_eq _
  obtain ⟨h, hh⟩ := mk_eq_mk_iff.1 this
  exact ⟨h, hh.symm⟩
variable [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem finite_meet (Γ : Subgroup X) [DiscreteTopology Γ] (θ : X →* X) (hc : Continuous θ)
    (f : CompactlySupportedContinuousMap X ℂ) {C : Set X} (hC : IsCompact C) :
    {δ : Γ | ∃ y ∈ C, f (y⁻¹ * δ * θ y) ≠ 0}.Finite := by
  have hK : IsCompact ((fun p : X × X => p.1 * p.2 * (θ p.1)⁻¹) '' (C ×ˢ tsupport f)) :=
    (hC.prod f.hasCompactSupport).image (by fun_prop)
  have ht := Γ.tendsto_coe_cofinite_of_discrete (isDiscrete_iff_discreteTopology.2 ‹_›)
  have hfin := ht hK.compl_mem_cocompact
  rw [mem_map, mem_cofinite] at hfin
  refine hfin.subset ?_
  rintro δ ⟨y, hy, hf⟩
  simp only [mem_compl_iff, mem_preimage, not_not]
  exact ⟨(y, y⁻¹ * δ * θ y), ⟨hy, subset_tsupport _ hf⟩, by simp [mul_assoc]⟩
private theorem tsum_lintegral_ne_top (Γ : Subgroup X) [DiscreteTopology Γ] (μ : Measure X) [μ.IsHaarMeasure]
    (θ : X →* X) (hc : Continuous θ) (hθ : ∀ g ∈ Γ, θ g ∈ Γ)
    (f : CompactlySupportedContinuousMap X ℂ) {C : Set X} (hC : IsCompact C)
    (hsupp : ∀ x, ∀ δ ∈ Γ, f (x⁻¹ * δ * θ x) ≠ 0 → ∃ g ∈ Γ, ∃ y ∈ C, x = g * y) :
    ∑' δ : Γ, ∫⁻ x in fundamentalDomain Γ, ‖f (x⁻¹ * δ * θ x)‖ₑ ∂μ ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hS := finite_meet Γ θ hc f hC
  set M : ℝ≥0∞ := ∑ _δ ∈ hS.toFinset, ENNReal.ofReal B with hM
  have hMt : M ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  have hm : MeasurableSet (mk Γ '' C) := (hC.image (continuous_mk Γ)).isClosed.measurableSet
  have hbd : ∀ x, ∑' δ : Γ, ‖f (x⁻¹ * δ * θ x)‖ₑ ≤ (mk Γ ⁻¹' (mk Γ '' C)).indicator (fun _ => M) x := by
    intro x
    by_cases hx : ∃ g ∈ Γ, ∃ y ∈ C, x = g * y
    · obtain ⟨g, hg, y, hy, rfl⟩ := hx
      rw [indicator_of_mem (show g * y ∈ mk Γ ⁻¹' (mk Γ '' C) from ⟨y, hy, (mk_mul_of_mem hg y).symm⟩)]
      have h1 : ∑' δ : Γ, ‖f ((g * y)⁻¹ * δ * θ (g * y))‖ₑ = ∑' δ : Γ, ‖f (y⁻¹ * δ * θ y)‖ₑ := by
        rw [← (twEquiv Γ θ hθ ⟨g, hg⟩).tsum_eq (fun δ : Γ => ‖f (y⁻¹ * δ * θ y)‖ₑ)]
        simp only [twEquiv_apply]
      rw [h1, tsum_eq_sum (s := hS.toFinset)]
      · refine Finset.sum_le_sum fun δ _ => ?_
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal (hB _)
      · intro δ hδ
        by_contra h0
        exact hδ (hS.mem_toFinset.2 ⟨y, hy, fun h => h0 (by simp [h])⟩)
    · have : ∀ δ : Γ, f (x⁻¹ * δ * θ x) = 0 := fun δ => by
        by_contra h0
        exact hx (hsupp x δ δ.2 h0)
      simp [this]
  rw [← lintegral_tsum fun δ => (Continuous.measurable (by fun_prop)).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hbd)
  rw [lintegral_indicator (measurable_mk Γ hm), setLIntegral_const,
    Measure.restrict_apply (measurable_mk Γ hm),
    ← quotientMeasure_apply μ (isFundamentalDomain_fundamentalDomain Γ μ) hm]
  exact ENNReal.mul_ne_top hMt ((quotientMeasure_mk_image_le μ hm).trans_lt hC.measure_lt_top).ne
omit [LocallyCompactSpace X] [T2Space X] in
private theorem isFund (Γ : Subgroup X) [DiscreteTopology Γ] (μ : Measure X) (θ : X →* X)
    (γ : X) {d : {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * γ * θ g} → Γ} (hθ : ∀ g ∈ Γ, θ g ∈ Γ) (hγ : γ ∈ Γ)
    (hd : ∀ i, (d i : X)⁻¹ * γ * θ (d i) = i.1) :
    IsFundamentalDomain ↥(Γ ⊓ twCent θ γ) (⋃ i, ((d i : Γ) : X) • fundamentalDomain Γ) μ := by
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  refine IsFundamentalDomain.mk' (MeasurableSet.iUnion fun i =>
    (measurableSet_fundamentalDomain Γ).const_smul _).nullMeasurableSet fun x => ?_
  obtain ⟨η, hη, -⟩ := existsUnique_smul_mem_fundamentalDomain Γ x
  change (η : X) * x ∈ fundamentalDomain Γ at hη
  set i : {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * γ * θ g} :=
    ⟨⟨η * γ * (θ η)⁻¹, Γ.mul_mem (Γ.mul_mem η.2 hγ) (Γ.inv_mem (hθ _ η.2))⟩,
      η⁻¹, Γ.inv_mem η.2, by simp⟩ with hi_def
  have hi : ((d i : X))⁻¹ * γ * θ (d i) = η * γ * (θ η)⁻¹ := hd i
  have hmem : ((d i : X) * η) ∈ Γ ⊓ twCent θ γ := by
    refine ⟨Γ.mul_mem (d i).2 η.2, ?_⟩
    change ((d i : X) * η)⁻¹ * γ * θ ((d i : X) * η) = γ
    calc ((d i : X) * η)⁻¹ * γ * θ ((d i : X) * η)
        = (η : X)⁻¹ * ((d i : X)⁻¹ * γ * θ (d i)) * θ η := by rw [map_mul]; group
      _ = γ := by rw [hi]; group
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_smul_set_iff']
    change ((d i : X))⁻¹ * (((d i : X) * η) * x) ∈ _
    convert hη using 1
    group
  · rintro ⟨ε, hε⟩ hεx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hεx
    rw [mem_smul_set_iff'] at hj
    change ((d j : X))⁻¹ * (ε * x) ∈ _ at hj
    have hεΓ : ε ∈ Γ := hε.1
    have hη' : (d j)⁻¹ * (⟨ε, hεΓ⟩ : Γ) = η :=
      eq_of_mul_mem_fundamentalDomain Γ (by push_cast; rw [mul_assoc]; exact hj) hη
    have hε' : ε = (d j : X) * η := by
      have := congrArg Subtype.val hη'
      push_cast at this
      rw [← this]
      group
    have hc : ε⁻¹ * γ * θ ε = γ := hε.2
    rw [hε'] at hc
    have hj1 : ((j.1 : Γ) : X) = (i.1 : X) := by
      rw [← hd j]
      calc ((d j : X))⁻¹ * γ * θ (d j)
          = η * (((d j : X) * η)⁻¹ * γ * θ ((d j : X) * η)) * (θ η)⁻¹ := by rw [map_mul]; group
        _ = η * γ * (θ η)⁻¹ := by rw [hc]
    have hji : j = i := Subtype.ext (Subtype.ext hj1)
    apply Subtype.ext
    change ε = (d i : X) * η
    rw [hε', hji]
private theorem integrable_quot_iff (H : Subgroup X) [DiscreteTopology H] (μ : Measure X)
    (h : RightCosetSpace H → ℂ) :
    Integrable h (quotientMeasure H μ) ↔ IntegrableOn (fun g => h (mk H g)) (fundamentalDomain H) μ := by
  rw [quotientMeasure_eq_map_fundamentalDomainEquiv, integrable_map_equiv,
    integrableOn_iff_comap_subtypeVal (measurableSet_fundamentalDomain H)]
  rfl
private theorem one_class (Γ : Subgroup X) [DiscreteTopology Γ] (μ : Measure X) [μ.IsHaarMeasure]
    (θ : X →* X) (hθ : ∀ g ∈ Γ, θ g ∈ Γ) (f : X → ℂ)
    (hI : ∀ δ : Γ, IntegrableOn (fun x => f (x⁻¹ * δ * θ x)) (fundamentalDomain Γ) μ)
    (hs : Summable fun δ : Γ => ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * δ * θ x)‖ ∂μ)
    (γ : X) (hγ : γ ∈ Γ) [DiscreteTopology ↥(Γ ⊓ twCent θ γ)] :
    HasSum (fun i : {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * γ * θ g} =>
        ∫ x in fundamentalDomain Γ, f (x⁻¹ * (i.1 : X) * θ x) ∂μ)
      (∫ y, f ((Quotient.out y)⁻¹ * γ * θ (Quotient.out y)) ∂quotientMeasure (Γ ⊓ twCent θ γ) μ) ∧
    Integrable (fun y => f ((Quotient.out y)⁻¹ * γ * θ (Quotient.out y))) (quotientMeasure (Γ ⊓ twCent θ γ) μ) := by
  classical
  have hd : ∀ i : {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * γ * θ g}, ∃ d : Γ,
      (d : X)⁻¹ * γ * θ d = i.1 := fun i => by
    obtain ⟨c, hc, h⟩ := i.2
    exact ⟨⟨c, hc⟩, h.symm⟩
  choose d hd using hd
  set E : {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * γ * θ g} → Set X :=
    fun i => ((d i : Γ) : X) • fundamentalDomain Γ with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (measurableSet_fundamentalDomain Γ).const_smul _
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hi hj
    rw [hE, mem_smul_set_iff'] at hi hj
    have h := eq_of_mul_mem_fundamentalDomain Γ (η₁ := (d i)⁻¹) (η₂ := (d j)⁻¹)
      (by push_cast; exact hi) (by push_cast; exact hj)
    apply hij
    rw [inv_inj] at h
    apply Subtype.ext
    apply Subtype.ext
    rw [← hd i, ← hd j, h]
  have hconj : ∀ i (x : X),
      ((d i : X) * x)⁻¹ * γ * θ ((d i : X) * x) = x⁻¹ * (i.1 : X) * θ x := by
    intro i x
    rw [← hd i, map_mul]
    group
  have hterm : ∀ i, ∫ x in E i, f (x⁻¹ * γ * θ x) ∂μ =
      ∫ x in fundamentalDomain Γ, f (x⁻¹ * (i.1 : X) * θ x) ∂μ := by
    intro i
    rw [hE]
    dsimp only
    rw [setIntegral_smul_set μ]
    simp_rw [hconj]
  have hnorm : ∀ i, ∫ x in E i, ‖f (x⁻¹ * γ * θ x)‖ ∂μ =
      ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * (i.1 : X) * θ x)‖ ∂μ := by
    intro i
    rw [hE]
    dsimp only
    rw [setIntegral_smul_set μ]
    simp_rw [hconj]
  have hEi : ∀ i, IntegrableOn (fun x => f (x⁻¹ * γ * θ x)) (E i) μ := by
    intro i
    have h := (measurePreserving_mul_left μ (d i : X)).integrableOn_comp_preimage
      (MeasurableEquiv.mulLeft (d i : X)).measurableEmbedding (f := fun x => f (x⁻¹ * γ * θ x)) (s := E i)
    have hpre : (fun x => (d i : X) * x) ⁻¹' (E i) = fundamentalDomain Γ := by
      ext x
      simp [hE, Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre] at h
    refine h.1 ?_
    simpa only [Function.comp_def, hconj] using hI i.1
  have hint : IntegrableOn (fun x => f (x⁻¹ * γ * θ x)) (⋃ i, E i) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm hEi ?_
    simp_rw [hnorm]
    exact hs.comp_injective Subtype.val_injective
  have h1 := hasSum_integral_iUnion hEm hdisj hint
  simp_rw [hterm] at h1
  have hinv : ∀ (g : ↥(Γ ⊓ twCent θ γ)) (x : X),
      f (((g : X) * x)⁻¹ * γ * θ ((g : X) * x)) = f (x⁻¹ * γ * θ x) := by
    intro g x
    have hc : (g : X)⁻¹ * γ * θ g = γ := g.2.2
    congr 1
    calc ((g : X) * x)⁻¹ * γ * θ ((g : X) * x) = x⁻¹ * ((g : X)⁻¹ * γ * θ g) * θ x := by
          rw [map_mul]; group
      _ = _ := by rw [hc]
  have hout : ∀ x : X, f ((Quotient.out (mk (Γ ⊓ twCent θ γ) x))⁻¹ * γ *
      θ (Quotient.out (mk (Γ ⊓ twCent θ γ) x))) = f (x⁻¹ * γ * θ x) := by
    intro x
    obtain ⟨h, hh⟩ := out_mk (Γ ⊓ twCent θ γ) x
    rw [hh, hinv]
  have hF := isFund Γ μ θ γ hθ hγ hd
  constructor
  · rw [integral_quotientMeasure]
    simp_rw [hout]
    rw [IsFundamentalDomain.setIntegral_eq (isFundamentalDomain_fundamentalDomain _ μ) hF hinv]
    exact h1
  · rw [integrable_quot_iff]
    simp_rw [hout]
    exact (IsFundamentalDomain.integrableOn_iff (isFundamentalDomain_fundamentalDomain _ μ) hF hinv).2 hint
end UpperTheory.ConvolutionTheory.G.UnitaryOne
end

set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace PositivityTheory.Rg.Tf.Loc
open UpperTheory.ConvolutionTheory.G.UnitaryOne
namespace UpperTheory.ConvolutionTheory.G
theorem _root_.solution :
    U1 := by
  intro X _ _ _ _ _ _ _ _ Γ _ μ _ _ θ hc hθ f ⟨C, hC, hsupp⟩ ι r hr hex huniq _
  have hfin := tsum_lintegral_ne_top Γ μ θ hc hθ f hC hsupp
  have hI : ∀ δ : Γ, IntegrableOn (fun x => f (x⁻¹ * δ * θ x)) (fundamentalDomain Γ) μ := fun δ =>
    ⟨(Continuous.aestronglyMeasurable (by fun_prop)),
      (ne_top_of_le_ne_top hfin (ENNReal.le_tsum δ)).lt_top⟩
  have hs : Summable fun δ : Γ => ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * δ * θ x)‖ ∂μ := by
    refine (ENNReal.summable_toReal hfin).congr fun δ => ?_
    rw [integral_norm_eq_lintegral_enorm (hI δ).1]
  refine ⟨?_, fun i => (one_class Γ μ θ hθ f hI hs (r i) (hr i)).2⟩
  have hsum : ∀ x : X, ∑ᶠ γ : Γ, f ((Quotient.out (mk Γ x))⁻¹ * (γ : X) * θ (Quotient.out (mk Γ x))) =
      ∑' γ : Γ, f (x⁻¹ * γ * θ x) := by
    intro x
    obtain ⟨h, hh⟩ := out_mk Γ x
    rw [hh, ← tsum_eq_finsum (L := SummationFilter.unconditional Γ),
      ← (twEquiv Γ θ hθ h).tsum_eq (fun δ : Γ => f (x⁻¹ * δ * θ x))]
    · simp only [twEquiv_apply]
    · exact (finite_meet Γ θ hc f (isCompact_singleton (x := (h : X) * x))).subset
        fun δ hδ => ⟨_, rfl, hδ⟩
  rw [integral_quotientMeasure]
  simp_rw [hsum]
  have h0 := hasSum_integral_of_summable_integral_norm hI hs
  let e : (Σ i : ι, {γ' : Γ // ∃ g ∈ Γ, (γ' : X) = g⁻¹ * r i * θ g}) → Γ := fun p => p.2.1
  have he : Function.Injective e := by
    rintro ⟨i, a, g, hg, ha⟩ ⟨j, b, k, hk, hb⟩ hab
    change a = b at hab
    subst hab
    have hij : i = j := huniq i j (g * k⁻¹) (Γ.mul_mem hg (Γ.inv_mem hk)) (by
      have : r j = k * (k⁻¹ * r j * θ k) * (θ k)⁻¹ := by group
      rw [this, ← hb, ha, map_mul, map_inv]
      group)
    subst hij
    rfl
  have hz : ∀ δ ∉ Set.range e, ∫ x in fundamentalDomain Γ, f (x⁻¹ * (δ : X) * θ x) ∂μ = 0 := by
    intro δ hδ
    have : ∀ x, f (x⁻¹ * (δ : X) * θ x) = 0 := fun x => by
      by_contra hne
      obtain ⟨i, hi⟩ := hex δ δ.2 ⟨x, hne⟩
      exact hδ ⟨⟨i, δ, hi⟩, rfl⟩
    simp [this]
  exact ((he.hasSum_iff hz).2 h0).sigma fun i => (one_class Γ μ θ hθ f hI hs (r i) (hr i)).1
end UpperTheory.ConvolutionTheory.G
