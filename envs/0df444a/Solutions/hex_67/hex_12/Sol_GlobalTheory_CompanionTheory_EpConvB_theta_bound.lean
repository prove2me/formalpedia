-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.theta_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:11:49.530062+00:00
-- url     : https://prove2.me/submissions/d6052b41-a0bf-4c73-b969-f9a60e19c4ad

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_0e.hex_ca.Thm_GlobalTheory_CompanionTheory_EpConvB_packing
import Theorems.hex_d3.hex_d1.Thm_GlobalTheory_CompanionTheory_EpConvB_exists_finiteModule_le
import Theorems.hex_2b.hex_03.Thm_GlobalTheory_CompanionTheory_EpConvB_sep_adele
import Theorems.hex_ef.hex_26.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_nonneg
import Theorems.hex_aa.hex_18.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.EpConvB.adeleWeight_zero
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {A : ℕ} (hA : Module.finrank ℚ K < A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : IdeleGroup K,
      Summable (fun a : K ↦ adeleWeight L A ((t : 𝔸[K]) * algebraMap K 𝔸[K] a)) ∧
      ∑' a : K, adeleWeight L A ((t : 𝔸[K]) * algebraMap K 𝔸[K] a) ≤
        c * (1 + ((ideleModule K t : ℝ))⁻¹) := by
  have hfr : Module.finrank ℝ (mixedSpace K) = Module.finrank ℚ K := mixedEmbedding.finrank K
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨P, hP, hpack⟩ := packing (E := mixedSpace K) (volume : Measure (mixedSpace K)) (A := A)
    (by rw [hfr]; exact hA) (by rw [hfr]; exact hd)
  obtain ⟨c₁, hc₁, hfin⟩ := exists_finiteModule_le L
  refine ⟨P * max 1 c₁, by positivity, fun t ↦ ?_⟩
  set s : ℝ := (ideleModule K t : ℝ)
  have hs : 0 < s := (ideleModule K t).2
  set f : K → ℝ := fun a ↦ adeleWeight L A ((t : 𝔸[K]) * algebraMap K 𝔸[K] a)
  set Y : K → mixedSpace K := fun a ↦ homeomorphMixedSpace K ((t : 𝔸[K]) * algebraMap K 𝔸[K] a).1
  have hf0 : ∀ a, 0 ≤ f a := fun a ↦ adeleWeight_nonneg _ _ _
  have hbound : ∀ F : Finset K, ∑ a ∈ F, f a ≤ P * max 1 c₁ * (1 + s⁻¹) := by
    intro F
    set F' := F.filter fun a ↦ ((t : 𝔸[K]) * algebraMap K 𝔸[K] a).2 ∈ idealFiniteAdeles L
    have hF' : ∀ a ∈ F', ((t : 𝔸[K]) * algebraMap K 𝔸[K] a).2 ∈ idealFiniteAdeles L :=
      fun a ha ↦ (Finset.mem_filter.1 ha).2
    have hsep : ∀ a ∈ F', ∀ a' ∈ F', a ≠ a' → s / c₁ ≤ ‖Y a - Y a'‖ ^ Module.finrank ℚ K :=
      fun a ha a' ha' hne ↦ sep_adele hc₁ hfin t (hF' a ha) (hF' a' ha') hne
    have hη : 0 < s / c₁ := by positivity
    have hinj : Set.InjOn Y F' := by
      intro a ha a' ha' h
      by_contra hne
      have := hsep a ha a' ha' hne
      rw [h, sub_self, norm_zero, zero_pow hd.ne'] at this
      exact absurd this (not_le.2 hη)
    have h1 : ∑ a ∈ F, f a = ∑ y ∈ F'.image Y, ((1 + ‖y‖) ^ A)⁻¹ := by
      rw [Finset.sum_image hinj, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [f, Y, adeleWeight]
    have h2 := hpack (s / c₁) hη (F'.image Y) (by
      intro y hy y' hy' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hy'
      rw [hfr]
      exact hsep a ha a' ha' fun h ↦ hne (by rw [h]))
    rw [h1]
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP
    have h3 : (s / c₁)⁻¹ = c₁ * s⁻¹ := by field_simp
    rw [h3]
    have h4 : 1 ≤ max 1 c₁ := le_max_left _ _
    have h5 : c₁ ≤ max 1 c₁ := le_max_right _ _
    have h6 : 0 ≤ s⁻¹ := by positivity
    nlinarith
  have hsum : Summable f := summable_of_sum_le hf0 hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
end GlobalTheory.CompanionTheory.EpConvB
