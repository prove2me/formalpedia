-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_smooth_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:18:18.90348+00:00
-- url     : https://prove2.me/submissions/68712fcb-d2ad-4daf-9bd4-ca8e41d1f18f

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Theorems.hex_68.hex_32.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_forall_norm_sub_le
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_90.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_finAvgFun_sub_le
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_51.hex_ec.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_finOne
import Theorems.hex_f2.hex_41.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_archConvFun_sub_archConvFun_le
import Theorems.hex_d7.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_archConvFun_sub_le
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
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
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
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
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
      (β : ArchMatrix K n → ℝ) (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β)
      (hβc : HasCompactSupport β)
      (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)),
      (∀ A, 0 ≤ β A) ∧
      ∫ x, ‖archConv ν hβ.continuous hβc hβu (finAvg U hU g) x - g x‖ ∂μ ≤ ε := by
  obtain ⟨V₀, hV₀c, hV₀⟩ := exists_compact_mem_nhds (1 : normOneGL K n)
  set Wc := V₀ * (V₀ * tsupport (g : normOneGL K n → ℂ))
  have hWc : IsCompact Wc := hV₀c.mul (hV₀c.mul g.hasCompactSupport)
  set M := μ.real Wc
  have hM : 0 ≤ M := measureReal_nonneg
  set ε₁ := ε / (2 * M + 2)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨V₁, hV₁, hgV₁⟩ := exists_forall_norm_sub_le g hε₁
  set V := V₁ ∩ V₀
  have hV : V ∈ 𝓝 (1 : normOneGL K n) := inter_mem hV₁ hV₀

  have hUo : IsOpen ((finOne K n) ⁻¹' interior V) := isOpen_interior.preimage continuous_finOne
  have hU1 : (1 : AdelicGLn.integralFiniteGL K n) ∈ (finOne K n) ⁻¹' interior V := by
    rw [mem_preimage, map_one]
    exact mem_interior_iff_mem_nhds.2 hV
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  set U : Subgroup (AdelicGLn.integralFiniteGL K n) := H.toOpenSubgroup.toSubgroup
  have hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)) := H.toOpenSubgroup.isOpen
  have hUV : ∀ u : U, finOne K n u ∈ V := fun u => interior_subset (hH u.2)

  set W : Set (ArchUnits K n) := (archProj K n) ⁻¹' interior V
  have hW : W ∈ 𝓝 (1 : ArchUnits K n) := by
    refine (isOpen_interior.preimage continuous_archProj).mem_nhds ?_
    rw [mem_preimage, map_one]
    exact mem_interior_iff_mem_nhds.2 hV
  have hWE : (Units.val : ArchUnits K n → ArchMatrix K n) '' W ∈ 𝓝 (1 : ArchMatrix K n) :=
    Units.isOpenMap_val.image_mem_nhds hW
  obtain ⟨b, hbsupp, hbc, hbsmooth, hbrange, hb1⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hWE
  have hb0 : ∀ A, 0 ≤ b A := fun A => (hbrange ⟨A, rfl⟩).1
  have hbu : tsupport b ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) :=
    hbsupp.trans (image_subset_range _ _)
  set c := ∫ A : ArchUnits K n, b A ∂ν
  have hc : 0 < c := by
    refine (hbsmooth.continuous.comp Units.continuous_val).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 1) ?_ (fun A => hb0 _) (by simp [hb1])
    exact HasCompactSupport.intro (isCompact_unitsSupport hbc hbu) fun A hA =>
      image_eq_zero_of_notMem_tsupport (f := b) hA
  set β : ArchMatrix K n → ℝ := fun A => b A * c⁻¹
  have hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β := hbsmooth.mul contDiff_const
  have hβc : HasCompactSupport β := hbc.mul_right
  have hβsupp : tsupport β ⊆ tsupport b := tsupport_mul_subset_left
  have hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) := hβsupp.trans hbu
  have hβ0 : ∀ A, 0 ≤ β A := fun A => mul_nonneg (hb0 A) (inv_nonneg.2 hc.le)
  have hβ1 : ∫ A : ArchUnits K n, β A ∂ν = 1 := by
    simp only [β]
    rw [integral_mul_const, mul_inv_cancel₀ hc.ne']
  have hβV : ∀ A : ArchUnits K n, (A : ArchMatrix K n) ∈ tsupport β → archProj K n A ∈ V := by
    intro A hA
    obtain ⟨A', hA', hAA'⟩ := hbsupp (hβsupp hA)
    rw [Units.ext hAA'] at hA'
    exact interior_subset hA'
  refine ⟨U, hU, β, hβ, hβc, hβu, hβ0, ?_⟩
  set h := finAvg U hU g
  have hhg : ∀ y, ‖h y - g y‖ ≤ ε₁ := fun y =>
    norm_finAvgFun_sub_le U hU g (fun u x => hgV₁ _ (hUV u).1 x) y
  have hpt : ∀ x, ‖archConv ν hβ.continuous hβc hβu h x - g x‖ ≤ 2 * ε₁ := by
    intro x
    have h1 := norm_archConvFun_sub_archConvFun_le ν hβ.continuous hβc hβu hβ0 hβ1 g h hhg x
    have h2 := norm_archConvFun_sub_le ν hβ.continuous hβc hβu hβ0 hβ1 hβV g
      (fun a ha x => hgV₁ a ha.1 x) x
    calc ‖archConv ν hβ.continuous hβc hβu h x - g x‖
        = ‖(archConvFun ν β h x - archConvFun ν β g x) + (archConvFun ν β g x - g x)‖ := by
          rw [archConv_apply]; congr 1; ring
      _ ≤ ε₁ + ε₁ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * ε₁ := by ring
  have hzero : ∀ x ∉ Wc, ‖archConv ν hβ.continuous hβc hβu h x - g x‖ = 0 := by
    intro x hx
    have hg0 : g x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hxg => hx ?_
      exact ⟨1, mem_of_mem_nhds hV₀, x, ⟨1, mem_of_mem_nhds hV₀, x, hxg, one_mul x⟩, one_mul x⟩
    have htsupp : tsupport (h : normOneGL K n → ℂ) ⊆
        (fun u : U => finOne K n (u : AdelicGLn.integralFiniteGL K n)) '' univ *
          tsupport (g : normOneGL K n → ℂ) := by
      refine closure_minimal (fun y hy => ?_)
        ((isCompact_finOne_image U hU).mul g.hasCompactSupport).isClosed
      by_contra hyC
      exact hy (finAvgFun_eq_zero_of_notMem U hU g hyC)
    have hf0 : archConvFun ν β h x = 0 := by
      refine archConvFun_eq_zero_of_notMem ν h fun hxs => hx ?_
      obtain ⟨a, ⟨A, hA, rfl⟩, y, hy, rfl⟩ := hxs
      obtain ⟨_, ⟨u, -, rfl⟩, z, hz, rfl⟩ := htsupp hy
      exact ⟨archProj K n A, (hβV A hA).2, finOne K n u * z, ⟨finOne K n u, (hUV u).2, z, hz, rfl⟩,
        rfl⟩
    rw [archConv_apply, hf0, hg0, sub_zero, norm_zero]
  calc ∫ x, ‖archConv ν hβ.continuous hβc hβu h x - g x‖ ∂μ
      = ∫ x in Wc, ‖archConv ν hβ.continuous hβc hβu h x - g x‖ ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ 2 * ε₁ * M := by
        refine (Real.le_norm_self _).trans ?_
        refine norm_setIntegral_le_of_norm_le_const hWc.measure_lt_top fun x _ => ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt x
    _ ≤ ε := by
        simp only [ε₁]
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
end GroundTheory.Automorphic.CuspidalSpectrum
