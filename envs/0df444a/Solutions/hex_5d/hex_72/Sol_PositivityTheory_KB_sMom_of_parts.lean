-- Prove2me | solution 1 for PositivityTheory.KB.sMom_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:05.070884+00:00
-- url     : https://prove2.me/submissions/d8383b76-efb7-4ad4-8357-7a33e2e482dc

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
import Theorems.hex_fb.hex_cf.Thm_PositivityTheory_KB_MomentRationality_Assem_lintegral_le_of_cover
import Theorems.hex_dd.hex_51.Thm_PositivityTheory_KB_MomentRationality_Assem_setLIntegral_preimage_mul_left
import Theorems.hex_f8.hex_7b.Thm_PositivityTheory_KB_MomentRationality_Assem_continuous_ofS
import Theorems.hex_3c.hex_77.Thm_PositivityTheory_KB_MomentRationality_Assem_ofS_latS_mul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
import Theorems.hex_e8.hex_b2.Thm_GroundTheory_Automorphic_RightCosetSpace_isMulRightInvariant_of_isFiniteMeasure_quotientMeasure
import Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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



set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB
open MomentRationality MomentRationality.Assem
namespace PositivityTheory.KB
theorem _root_.solution (hD : SDisc) (hH : SHtB) (hI : SIntB) (hR : SRed) (h : SHt) : SMom := by
  intro L _ _ hL A
  refine ⟨A + 2, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hdisc, hcount⟩ := hD L N
  haveI := hdisc
  haveI := hcount
  obtain ⟨hcont, hinv, ⟨c0, hc0, hge⟩, -⟩ := h L hL N hN1
  obtain ⟨ι, hfin, c, M, T, hrat, hcov⟩ := hR L hL N hN1
  haveI := hfin
  let μ : Measure (Sp L N) := Measure.haar
  have hF : IsFundamentalDomain (latS L N)
      (GroundTheory.Automorphic.RightCosetSpace.fundamentalDomain (latS L N)) μ :=
    GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_fundamentalDomain _ μ
  have hpos : ∀ x : Sp L N, 0 ≤ ht (ofS L N x) := fun x => le_trans hc0.le (hge _)
  have key : ∀ n : ℕ, n + 1 < N →
      ∫⁻ x in GroundTheory.Automorphic.RightCosetSpace.fundamentalDomain (latS L N),
        ENNReal.ofReal (ht (ofS L N x) ^ n) ∂μ < ∞ := by
    intro n hn
    let f : Sp L N → ℝ≥0∞ := fun x => ENNReal.ofReal (ht (ofS L N x) ^ n)
    have hfinv : ∀ γ ∈ latS L N, ∀ x, f (γ * x) = f x := by
      intro γ hγ x
      obtain ⟨δ, hδ⟩ := PositivityTheory.KB.MomentRationality.Assem.ofS_latS_mul hγ x
      simp only [f, hδ, hinv]
    have hcover : ∀ x ∈ GroundTheory.Automorphic.RightCosetSpace.fundamentalDomain (latS L N),
        ∃ γ ∈ latS L N, γ * x ∈ ⋃ j, (fun y => (c j)⁻¹ * y) ⁻¹' Sieg L N M T := by
      intro x _
      obtain ⟨γ, hγ, j, hj⟩ := hcov x
      exact ⟨γ, hγ, Set.mem_iUnion.2 ⟨j, hj⟩⟩
    refine lt_of_le_of_lt (PositivityTheory.KB.MomentRationality.Assem.lintegral_le_of_cover μ (latS L N) hF f hfinv hcover) ?_
    refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun j _ => ?_
    rw [PositivityTheory.KB.MomentRationality.Assem.setLIntegral_preimage_mul_left]
    obtain ⟨C, hC⟩ := hH L hL N hN1 (c j) (hrat j) M
    have hN2 : 2 ≤ N := by omega
    refine hI L hL N hN2 μ M T ((2 * n : ℕ) : ℝ) (by
        have : (n : ℝ) + 1 < N := by exact_mod_cast hn
        push_cast
        linarith) (ENNReal.ofReal (max C 0 ^ n)) ENNReal.ofReal_ne_top
      (fun y => f (c j * y)) ?_
    intro p hp s hs _ k hk
    have h1 : ht (ofS L N (c j * (p * dg L N s hs * k))) ≤ max C 0 * Real.exp (2 * W s) :=
      le_trans (hC p hp s hs k hk)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have h2 : ht (ofS L N (c j * (p * dg L N s hs * k))) ^ n ≤
        max C 0 ^ n * Real.exp (((2 * n : ℕ) : ℝ) * W s) := by
      calc _ ≤ (max C 0 * Real.exp (2 * W s)) ^ n := pow_le_pow_left₀ (hpos _) h1 n
        _ = max C 0 ^ n * Real.exp (((2 * n : ℕ) : ℝ) * W s) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
    calc f (c j * (p * dg L N s hs * k))
        ≤ ENNReal.ofReal (max C 0 ^ n * Real.exp (((2 * n : ℕ) : ℝ) * W s)) :=
          ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal (max C 0 ^ n) * ENNReal.ofReal (Real.exp (((2 * n : ℕ) : ℝ) * W s)) :=
          ENNReal.ofReal_mul (pow_nonneg (le_max_right _ _) _)
  have hvol : μ (GroundTheory.Automorphic.RightCosetSpace.fundamentalDomain (latS L N)) < ∞ := by
    have := key 0 (by omega)
    simpa using this
  haveI : IsFiniteMeasure (GroundTheory.Automorphic.RightCosetSpace.quotientMeasure (latS L N) μ) := by
    refine ⟨?_⟩
    have h0 := GroundTheory.Automorphic.RightCosetSpace.lintegral_quotientMeasure (latS L N) μ (fun _ => 1)
    rw [lintegral_one, setLIntegral_one] at h0
    rw [h0]
    exact hvol
  have hright : μ.IsMulRightInvariant :=
    GroundTheory.Automorphic.RightCosetSpace.isMulRightInvariant_of_isFiniteMeasure_quotientMeasure (latS L N) μ
  refine ⟨⟨μ, _, inferInstance, hright, hF, hvol⟩, ?_⟩
  refine ⟨((hcont.comp (PositivityTheory.KB.MomentRationality.Assem.continuous_ofS)).pow A).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => pow_nonneg (hpos x) A)]
  exact key A (by omega)
end PositivityTheory.KB
