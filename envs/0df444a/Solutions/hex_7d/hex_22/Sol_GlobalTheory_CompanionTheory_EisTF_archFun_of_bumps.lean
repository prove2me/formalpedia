-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.archFun_of_bumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:12:50.428613+00:00
-- url     : https://prove2.me/submissions/941e0397-edb3-430e-8b9a-6dd10d372a7b

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
import Theorems.hex_a1.hex_ef.Thm_GlobalTheory_CompanionTheory_EisTF_exists_schwartz
import Theorems.hex_da.hex_52.Thm_GlobalTheory_CompanionTheory_EisTF_hms_mul
import Theorems.hex_ce.hex_e8.Thm_GlobalTheory_CompanionTheory_EisTF_norm_fst
import Theorems.hex_3f.hex_cb.Thm_GlobalTheory_CompanionTheory_EisTF_norm_snd
import Theorems.hex_40.hex_c2.Thm_GlobalTheory_CompanionTheory_EisTF_sq_fst
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_CompanionTheory_EisTF_unit_fst
import Theorems.hex_20.hex_19.Thm_GlobalTheory_CompanionTheory_EisTF_unit_snd
import Theorems.hex_14.hex_8d.Thm_GlobalTheory_CompanionTheory_EisTF_single_fst
import Theorems.hex_c3.hex_ee.Thm_GlobalTheory_CompanionTheory_EisTF_single_snd
import Theorems.hex_19.hex_18.Thm_GlobalTheory_CompanionTheory_EisTF_fst_pos
import Theorems.hex_d5.hex_58.Thm_GlobalTheory_CompanionTheory_EisTF_parity_nonneg
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompanionTheory_EisTF_parity_one
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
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
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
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
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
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
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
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
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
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
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf


section
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}
private theorem exists_diag_lemma_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : Type} [Fintype κ] (i₀ : κ) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ F : (κ → E) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      ∀ s : E, F (fun _ => s) = f s := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : E)
  let β : ContDiffBump (0 : κ → E) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, by linarith⟩
  refine ⟨fun y => f (y i₀) * β y, ?_, ?_, ?_⟩
  · exact (hf.comp (f := fun y : κ → E => y i₀) (by fun_prop)).mul β.contDiff
  · exact HasCompactSupport.mul_left (f := fun y : κ → E => f (y i₀)) β.hasCompactSupport
  · intro s
    by_cases hs : f s = 0
    · simp [hs]
    · have hs' : s ∈ Metric.closedBall (0 : E) R := hR (subset_tsupport f hs)
      have hb : β (fun _ => s) = 1 := by
        apply β.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right] at hs' ⊢
        exact (pi_norm_const_le s).trans (hs'.trans (le_max_left _ _))
      simp [hb]
end GlobalTheory.CompanionTheory.EisTF
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution : RealBump → CplxBump → SignChar → ArchFun := by
  intro hR hC hS k _ _ ι _ _ i₀ χ hχ δ hδ
  obtain ⟨m, hm⟩ := hS k χ hχ
  choose F f hFc hFcs hfc hfcs hF1 hf1 hfpos hfpar hFv using
    fun w : {w : InfinitePlace k // w.IsReal} => hR ι i₀ (m w) δ hδ
  obtain ⟨G, g, hGc, hGcs, hgc, hgcs, hG1, hg1, hgpos, hGpos, hGv⟩ := hC ι i₀ δ hδ
  choose F' hF'c hF'cs hF'd using fun w => exists_diag_lemma_2 (κ := Unit) () (hfc w) (hfcs w)
  obtain ⟨G', hG'c, hG'cs, hG'd⟩ := exists_diag_lemma_2 (κ := Unit) () hgc hgcs
  obtain ⟨φ, hφ⟩ := exists_schwartz hFc hFcs hGc hGcs
  obtain ⟨φ₁, hφ₁⟩ := exists_schwartz hF'c hF'cs hG'c hG'cs
  have hdiag : ∀ t : InfiniteAdeleRing k, rd φ₁ (fun _ : Unit => t) =
      (((∏ w, f w ((homeomorphMixedSpace k t).1 w)) *
        ∏ w : {w : InfinitePlace k // w.IsComplex}, g ((homeomorphMixedSpace k t).2 w) : ℝ) : ℂ) := by
    intro t
    simp only [rd, hφ₁, prodFun, hF'd, hG'd]
  have hrd : ∀ v : ι → InfiniteAdeleRing k,
      rd φ v = ((prodFun F G (fun j => homeomorphMixedSpace k (v j)) : ℝ) : ℂ) := fun v => hφ _
  have hite : ∀ a : InfiniteAdeleRing k,
      (∏ w, if 0 < (homeomorphMixedSpace k a).1 w then (1 : ℂ) else (-1) ^ m w) =
        (((∏ w, if 0 < (homeomorphMixedSpace k a).1 w then (1 : ℝ) else (-1) ^ m w) : ℝ) : ℂ) := by
    intro a
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    split_ifs <;> simp
  refine ⟨φ, φ₁, ?_, ?_, ?_, ?_⟩
  · rw [hrd]
    simp only [prodFun, single_fst, single_snd, hF1, hG1, Finset.prod_const_one, mul_one,
      Complex.ofReal_one]
  · intro a ha
    have hg' : ∀ w : {w : InfinitePlace k // w.IsComplex},
        g ((homeomorphMixedSpace k (a : InfiniteAdeleRing k)).2 w) = 1 :=
      fun w => hg1 _ ((norm_snd _ w).trans (ha w.1))
    have hf' : ∀ w, f w ((homeomorphMixedSpace k (a : InfiniteAdeleRing k)).1 w) =
        if 0 < (homeomorphMixedSpace k (a : InfiniteAdeleRing k)).1 w then 1 else (-1) ^ m w :=
      fun w => parity_one (hf1 w) (hfpar w) ((norm_fst _ w).trans (ha w.1))
    rw [hdiag, hm a, hite]
    simp only [hg', hf', Finset.prod_const_one, mul_one]
  · intro a
    refine ⟨(∏ w, f w ((homeomorphMixedSpace k (a : InfiniteAdeleRing k)).1 w) *
        (if 0 < (homeomorphMixedSpace k (a : InfiniteAdeleRing k)).1 w then (1 : ℝ) else (-1) ^ m w)) *
        ∏ w : {w : InfinitePlace k // w.IsComplex}, g ((homeomorphMixedSpace k (a : InfiniteAdeleRing k)).2 w),
      ?_, ?_⟩
    · exact mul_nonneg (Finset.prod_nonneg fun w _ => parity_nonneg (hfpos w) (hfpar w) _)
        (Finset.prod_nonneg fun w _ => hgpos _)
    · rw [hdiag, hm a, hite, ← Complex.ofReal_mul, Finset.prod_mul_distrib]
      congr 1
      ring
  · intro v hv
    refine ⟨fun t => ?_, fun hne w => ?_, fun hpos => ?_⟩
    · have h1 : ∀ w : {w : InfinitePlace k // w.IsReal},
          (fun j => (homeomorphMixedSpace k ((t • v) j)).1 w) =
            (homeomorphMixedSpace k t).1 w • fun j => (homeomorphMixedSpace k (v j)).1 w := by
        intro w
        funext j
        simp [Pi.smul_apply, smul_eq_mul, hms_mul]
      have h2 : ∀ w : {w : InfinitePlace k // w.IsComplex},
          (fun j => (homeomorphMixedSpace k ((t • v) j)).2 w) =
            (homeomorphMixedSpace k t).2 w • fun j => (homeomorphMixedSpace k (v j)).2 w := by
        intro w
        funext j
        simp [Pi.smul_apply, smul_eq_mul, hms_mul]
      have hF' : ∀ w (s : ℝ), F w (s • fun j => (homeomorphMixedSpace k (v j)).1 w) =
          f w s * F w (fun j => (homeomorphMixedSpace k (v j)).1 w) :=
        fun w s => (hFv w _ (unit_fst hv w)).1 s
      have hG' : ∀ w (z : ℂ), G (z • fun j => (homeomorphMixedSpace k (v j)).2 w) =
          g z * G (fun j => (homeomorphMixedSpace k (v j)).2 w) :=
        fun w z => (hGv _ (unit_snd hv w)).1 z
      rw [hrd, hrd, hdiag, ← Complex.ofReal_mul]
      congr 1
      simp only [prodFun, h1, h2, hF', hG', Finset.prod_mul_distrib]
      ring
    · rw [hrd] at hne
      have hne' : prodFun F G (fun j => homeomorphMixedSpace k (v j)) ≠ 0 := by exact_mod_cast hne
      unfold prodFun at hne'
      have hA := left_ne_zero_of_mul hne'
      have hB := right_ne_zero_of_mul hne'
      rw [Finset.prod_ne_zero_iff] at hA hB
      by_cases hw : w.IsReal
      · have h := (hFv ⟨w, hw⟩ _ (unit_fst hv ⟨w, hw⟩)).2.1 (hA ⟨w, hw⟩ (Finset.mem_univ _))
        simp only [sq_fst] at h
        exact h
      · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
        have h := (hGv _ (unit_snd hv ⟨w, hw'⟩)).2 (hB ⟨w, hw'⟩ (Finset.mem_univ _))
        simp only [norm_snd] at h
        exact h
    · refine ⟨prodFun F G (fun j => homeomorphMixedSpace k (v j)), ?_, hrd v⟩
      unfold prodFun
      refine mul_nonneg (Finset.prod_nonneg fun w _ => ?_) (Finset.prod_nonneg fun w _ => hGpos _)
      exact (hFv w _ (unit_fst hv w)).2.2 (fst_pos w (hpos w.1))
end GlobalTheory.CompanionTheory.EisTF
