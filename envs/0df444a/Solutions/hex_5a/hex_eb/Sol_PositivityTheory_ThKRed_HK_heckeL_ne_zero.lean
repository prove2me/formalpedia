-- Prove2me | solution 1 for PositivityTheory.ThKRed.HK.heckeL_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:07.940557+00:00
-- url     : https://prove2.me/submissions/26bea718-0f53-48b8-b860-ba9c3c14293d

import Mathlib
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Theorems.hex_3f.hex_ea.Thm_PositivityTheory_ThKRed_HK_hasProd_euler
import Theorems.hex_28.hex_9c.Thm_PositivityTheory_ThKRed_HK_params_of
import Theorems.hex_88.hex_ef.Thm_PositivityTheory_ThKRed_HK_exists_weights
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_1b.hex_0d.Thm_GroundTheory_Global_HeckeCharacter_LFunction_eq_mul_completedLFunction
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_05.hex_4b.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq_rootNumber_mul_of_not
import Theorems.hex_6a.hex_b7.Thm_GroundTheory_Global_HeckeCharacter_continuation_ne_zero_of_one_le_re
import Theorems.hex_d4.hex_ce.Thm_GroundTheory_Global_HeckeCharacter_differentiable_completedLFunction
import Theorems.hex_34.hex_de.Thm_GroundTheory_Global_HeckeCharacter_differentiable_cpow_mul_gammaFactor_inv
import Theorems.hex_52.hex_79.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_cpow_ne_zero
import Theorems.hex_b5.hex_45.Thm_GroundTheory_Global_HeckeCharacter_infiniteWeight_inv_of_isComplex
import Theorems.hex_01.hex_ac.Thm_GroundTheory_Global_HeckeCharacter_infiniteWeight_of_forall
import Theorems.hex_72.hex_12.Thm_GroundTheory_Global_HeckeCharacter_rootNumber_mul_rootNumber_inv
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
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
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
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_20.hex_d6.Thm_GroundTheory_Global_hasProd_euler
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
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
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKRed PositivityTheory.ThKRed.HK
open NumberField IsDedekindDomain Complex Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open Formalism.L2.Host (HChar atInf atFin unif unif_spec)
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.ThKRed.HK
theorem _root_.solution [IsTotallyComplex E] {I : Type} [Fintype I] {φ : I → E →+* ℂ} (hφ : IsCMType φ)
    {χ : HChar E} {n : I → ℤ} (hu : χ.IsUnitary) (hn : χ.HasInf φ n) (h0 : ∃ i, n i ≠ 0) :
    ∃ L, IsHeckeL χ L ∧ ∀ z : ℤ, (∀ i, 0 < 2 * z + |n i|) → L z ≠ 0 := by
  obtain ⟨e, m, hm, hk⟩ := exists_weights hφ hn
  set μ := hc χ hu with hμ
  have hp := params_of χ hu m hk
  have hw : ∀ w, μ.infiniteWeight w = m w := fun w => congrArg Prod.fst (hp w)
  have ht : ∀ w, μ.infiniteTau w = 0 := fun w => congrArg Prod.snd (hp w)
  have hc' : ∀ w : InfinitePlace E, w.IsComplex := IsTotallyComplex.isComplex
  obtain ⟨i₀, hi₀⟩ := h0
  have hm0 : m (e i₀) ≠ 0 := fun h => hi₀ (abs_eq_zero.1 (by rw [← hm, h, abs_zero]))
  have h1 : ¬ ∃ τ : ℝ, ∀ x : IdeleGroup E, (μ.toIdele x : ℂ) = ((ideleModule E x : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I) :=
    fun ⟨τ, hτ⟩ => hm0 ((hw _).symm.trans (HeckeCharacter.infiniteWeight_of_forall hτ _))
  have h2 : ¬ ∃ τ : ℝ, ∀ x : IdeleGroup E, (μ⁻¹.toIdele x : ℂ) = ((ideleModule E x : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I) :=
    fun ⟨τ, hτ⟩ => hm0 (by
      have := HeckeCharacter.infiniteWeight_of_forall hτ (e i₀)
      rw [μ.infiniteWeight_inv_of_isComplex (hc' _), hw] at this
      omega)
  let G : HeckeCharacter E → ℂ → ℂ := fun ν s =>
    (ν.discrNormConductor : ℂ) ^ (-(s / 2)) * (ν.gammaFactor s)⁻¹ * ν.completedLFunction s
  have hG1 : Differentiable ℂ (G μ) := μ.differentiable_cpow_mul_gammaFactor_inv.mul (μ.differentiable_completedLFunction h1)
  have hG2 : Differentiable ℂ (G μ⁻¹) :=
    μ⁻¹.differentiable_cpow_mul_gammaFactor_inv.mul (μ⁻¹.differentiable_completedLFunction h2)
  have hL : ∀ (ν : HeckeCharacter E) (s : ℂ), 1 < s.re → G ν s = ν.LFunction s := fun ν s hs =>
    (ν.LFunction_eq_mul_completedLFunction hs).symm
  refine ⟨G μ, ⟨hG1, fun s hs => by rw [hL μ s hs]; exact hasProd_euler χ hu hs⟩, fun z hz => ?_⟩
  rcases le_or_gt 1 z with hz1 | hz1
  · exact μ.continuation_ne_zero_of_one_le_re h1 hG1 (hL μ) (by simpa using (by exact_mod_cast hz1 : (1 : ℝ) ≤ z))
  have h3 : G μ⁻¹ (1 - z) ≠ 0 := μ⁻¹.continuation_ne_zero_of_one_le_re h2 hG2 (hL μ⁻¹) (by
    have : (z : ℝ) ≤ 0 := by exact_mod_cast (by omega : z ≤ 0)
    simp only [sub_re, one_re, intCast_re]; linarith)
  have hW : μ.rootNumber ≠ 0 := left_ne_zero_of_mul_eq_one μ.rootNumber_mul_rootNumber_inv
  refine mul_ne_zero (mul_ne_zero (μ.discrNormConductor_cpow_ne_zero _) (inv_ne_zero ?_)) ?_
  · refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
    rw [HeckeCharacter.infiniteGamma, if_neg (not_isReal_iff_isComplex.2 (hc' w)), ht, hw, Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos ?_)
    · rw [Ne, cpow_eq_zero_iff, not_and_or]
      exact Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))
    · have h4 := hz (e.symm w)
      rw [← hm, e.apply_symm_apply, ← Int.natCast_natAbs] at h4
      have h5 : (0 : ℝ) < 2 * z + ((m w).natAbs : ℝ) := by
        have h6 := (Int.cast_lt (R := ℝ)).2 h4
        rwa [Int.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h6
      simp only [ofReal_zero, zero_mul, add_zero, add_re, intCast_re, div_ofNat_re, natCast_re]
      linarith
  · rw [μ.completedLFunction_eq_rootNumber_mul_of_not h1]
    exact mul_ne_zero hW (right_ne_zero_of_mul h3)
end PositivityTheory.ThKRed.HK
