-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.l2glue_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:11:59.573273+00:00
-- url     : https://prove2.me/submissions/e10b57f3-4692-4918-99a3-e36842fcc89f

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
import Theorems.hex_fc.hex_14.Thm_PositivityTheory_Rg_Rs_l2glue_tail
import Theorems.hex_76.hex_e1.Thm_PositivityTheory_Rg_Rs_l2glue_integral_le_toReal
import Theorems.hex_3d.hex_0f.Thm_PositivityTheory_Rg_Rs_l2glue_unfold
import Theorems.hex_75.hex_61.Thm_PositivityTheory_Rg_Rs_l2glue_isCompact_sset
import Theorems.hex_70.hex_f5.Thm_PositivityTheory_Rg_Rs_l2glue_swap
import Theorems.hex_1d.hex_46.Thm_PositivityTheory_Rg_Rs_l2glue_count_le
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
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
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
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
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : An.L2DecayOfCountEscape := by
  intro hCount hEsc K _ _ n r hr hrn μ _ φ F hφ hinv hF hfin Q hQ
  obtain ⟨D, hD, hD0⟩ := exists_isCompact_superset_unipFundamentalDomain (K := K) (n := n) (r := r)
  obtain ⟨C, hC⟩ := l2glue.count_le hCount hr hrn hD hQ
  have hhm : Measurable fun x : AdelicGLn.AdelicGL K n => ‖φ x‖ₑ ^ 2 := hφ.measurable.enorm.pow_const 2
  have hρ : 0 ≤ An.rho K n r := by
    unfold An.rho
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 this)) two_pos.le)
  have hC₁ : 0 < max C 0 + 1 := by positivity
  have key : ∀ T : Set (AdelicGLn.AdelicGL K n), IsCompact T → ∀ᶠ t in atTop,
      Real.exp (-(2 * An.rho K n r * t)) * ∫ g in Q, ‖An.ctn r φ (An.aR K n r t * g)‖ ^ 2 ∂μ ≤
        (max C 0 + 1) * (∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ).toReal := by
    intro T hT
    filter_upwards [hEsc K n r hr hrn D Q T hD hQ hT, eventually_ge_atTop 0] with t ht ht0
    have hS := l2glue.isCompact_sset r t hD hQ
    have h1 := l2glue.integral_le_toReal (μ.restrict Q) (fun g => An.ctn r φ (An.aR K n r t * g))
    have h2 := l2glue.swap μ φ hφ r t hD hD0 hQ
    have h3 := l2glue.unfold (An.lat K n) μ F (l2glue.sset K n r t D Q) T hF hS.isClosed.measurableSet
      hT.isClosed.measurableSet (fun x => ‖φ x‖ₑ ^ 2) hhm
      (fun γ hγ x => by show ‖φ (γ * x)‖ₑ ^ 2 = ‖φ x‖ₑ ^ 2; rw [hinv γ hγ x]) _ (hC t ht0) (by
        intro γ hγ x hx hxT
        obtain ⟨⟨X, q⟩, ⟨hX, hq⟩, e⟩ := hx
        simp only at e
        exact ht γ⁻¹ (inv_mem hγ) X hX q hq (by rw [e, ← mul_assoc, inv_mul_cancel, one_mul]; exact hxT))
    have hfinT : ∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set Set.sdiff_subset) hfin).ne
    have h4 : (∫ g in Q, ‖An.ctn r φ (An.aR K n r t * g)‖ ^ 2 ∂μ) ≤
        (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ) * (∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ).toReal := by
      calc _ ≤ _ := h1
        _ ≤ (((⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℕ) : ℝ≥0∞) * ∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfinT) (h2.trans h3)
        _ = _ := by rw [ENNReal.toReal_mul]; simp
    have hE := Real.exp_pos (2 * An.rho K n r * t)
    have hx : 0 ≤ 2 * An.rho K n r * t := mul_nonneg (mul_nonneg zero_le_two hρ) ht0
    have hN : (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ) ≤ max C 0 * Real.exp (2 * An.rho K n r * t) + 1 := by
      have h6 : (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ) ≤ ⌈max C 0 * Real.exp (2 * An.rho K n r * t)⌉₊ := by
        exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left C 0) hE.le)
      exact h6.trans (Nat.ceil_lt_add_one (by positivity)).le
    have he1 : Real.exp (-(2 * An.rho K n r * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hee : Real.exp (-(2 * An.rho K n r * t)) * Real.exp (2 * An.rho K n r * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : Real.exp (-(2 * An.rho K n r * t)) * (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ) ≤ max C 0 + 1 := by
      calc _ ≤ Real.exp (-(2 * An.rho K n r * t)) * (max C 0 * Real.exp (2 * An.rho K n r * t) + 1) :=
            mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
        _ = max C 0 + Real.exp (-(2 * An.rho K n r * t)) := by linear_combination max C 0 * hee
        _ ≤ max C 0 + 1 := by linarith
    calc _ ≤ Real.exp (-(2 * An.rho K n r * t)) * ((⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ) *
            (∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ).toReal) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = (Real.exp (-(2 * An.rho K n r * t)) * (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℝ)) *
            (∫⁻ x in F \ T, ‖φ x‖ₑ ^ 2 ∂μ).toReal := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 ENNReal.toReal_nonneg
  have htail := l2glue.tail μ F (fun x => ‖φ x‖ₑ ^ 2) hfin
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun t => lt_of_lt_of_le ha
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => by positivity)), fun ε hε => ?_⟩
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (2 * (max C 0 + 1))) := by
    rw [ENNReal.ofReal_pos]; positivity
  obtain ⟨k, hk⟩ := (htail.eventually (gt_mem_nhds hε')).exists
  filter_upwards [key _ (isCompact_compactCovering _ k)] with t ht
  have hk' : (∫⁻ x in F \ compactCovering _ k, ‖φ x‖ₑ ^ 2 ∂μ).toReal < ε / (2 * (max C 0 + 1)) := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hk
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc _ ≤ _ := ht
    _ < (max C 0 + 1) * (ε / (2 * (max C 0 + 1))) := mul_lt_mul_of_pos_left hk' hC₁
    _ = ε / 2 := by field_simp
    _ ≤ ε := by linarith
end PositivityTheory.Rg.Rs
