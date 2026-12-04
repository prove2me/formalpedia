-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:19:02.343486+00:00
-- url     : https://prove2.me/submissions/4a4abec4-00a0-494d-bff5-085db6226ad9

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal
import Theorems.hex_f9.hex_79.Thm_GroundTheory_Global_norm_natCast_cpow_neg_mul_I
import Theorems.hex_df.hex_9b.Thm_GroundTheory_Global_HeckeCharacter_norm_coeff_asIdeal_of_not_dvd
import Theorems.hex_72.hex_50.Thm_GroundTheory_Global_HeckeCharacter_coeff_pow_asIdeal
import Theorems.hex_02.hex_97.Thm_GroundTheory_Global_one_le_norm_euler_comb
import Theorems.hex_61.hex_bb.Thm_GroundTheory_Global_HeckeCharacter_LFunction_hasProd_all
import Theorems.hex_ed.hex_82.Thm_GroundTheory_Global_HeckeCharacter_LFunction_one
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_67.hex_00.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_dvd
import Theorems.hex_da.hex_19.Thm_GroundTheory_Global_HeckeCharacter_coeff_one
import Theorems.hex_42.hex_14.Thm_GroundTheory_Global_HeckeCharacter_norm_coeff_le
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
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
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
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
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
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf



set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * χ.LFunction (σ + t * I) ^ 4 *
      (χ ^ 2).LFunction (σ + 2 * t * I)‖ := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have P0 := (1 : HeckeCharacter K).LFunction_hasProd_all h0
  rw [LFunction_one] at P0
  have P := ((P0.pow 3).mul ((χ.LFunction_hasProd_all h1).pow 4)).mul
    ((χ ^ 2).LFunction_hasProd_all h2)
  have hcl : IsClosed {x : ℂ | 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  refine hcl.mem_of_tendsto (show Tendsto _ _ _ from P) (Eventually.of_forall fun S ↦ ?_)
  simp only [Set.mem_ofPred_eq, norm_prod]
  refine Finset.one_le_prod fun v _ ↦ ?_

  have hN1 := one_lt_absNorm_asIdeal v
  have hNpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := Nat.cast_pos.2 (zero_lt_one.trans hN1)
  set N : ℕ := Ideal.absNorm v.asIdeal with hN
  set a : ℝ := (N : ℝ) ^ (-σ) with ha
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hNpos.le _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN1) (by linarith)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hac : (N : ℂ) ^ (-(σ : ℂ)) = a := by
    rw [ha, ofReal_cpow hNpos.le, ofReal_natCast, ofReal_neg]
  set u : ℂ := (N : ℂ) ^ (-((t : ℂ) * I)) with hu
  have hu1 : ‖u‖ = 1 := norm_natCast_cpow_neg_mul_I (zero_lt_one.trans hN1) t
  have e1 : (N : ℂ) ^ (-((σ : ℂ) + t * I)) = a * u := by
    rw [neg_add, cpow_add _ _ hNc, hac]
  have e2 : (N : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) = a * u ^ 2 := by
    rw [show -((σ : ℂ) + 2 * t * I) = -(σ : ℂ) + (2 : ℕ) * (-((t : ℂ) * I)) by push_cast; ring,
      cpow_add _ _ hNc, cpow_nat_mul, hac]
  have hone : (1 : HeckeCharacter K).coeff v.asIdeal = 1 := coeff_one v.ne_bot
  rw [hone, one_mul, hac, e1, e2]
  have key : ∀ z w : ℂ, (‖z‖ = 1 ∧ w = z ^ 2) ∨ (z = 0 ∧ ‖w‖ ≤ 1) →
      1 ≤ ‖(1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * z)⁻¹ ^ 4 * (1 - a * w)⁻¹‖ :=
    fun z w h ↦ one_le_norm_euler_comb ha₀ ha₁ h
  have k := key (χ.coeff v.asIdeal * u) ((χ ^ 2).coeff v.asIdeal * u ^ 2) ?_
  · have e : (1 - (a : ℂ))⁻¹ ^ 3 * (1 - χ.coeff v.asIdeal * (a * u))⁻¹ ^ 4 *
        (1 - (χ ^ 2).coeff v.asIdeal * (a * u ^ 2))⁻¹ =
        (1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * (χ.coeff v.asIdeal * u))⁻¹ ^ 4 *
          (1 - a * ((χ ^ 2).coeff v.asIdeal * u ^ 2))⁻¹ := by ring
    rw [e]
    exact k
  by_cases hv : v.asIdeal ∣ χ.conductor
  · right
    refine ⟨by rw [χ.coeff_asIdeal_of_dvd hv, zero_mul], ?_⟩
    rw [norm_mul, norm_pow, hu1, one_pow, mul_one]
    exact (χ ^ 2).norm_coeff_le _
  · left
    refine ⟨by rw [norm_mul, χ.norm_coeff_asIdeal_of_not_dvd hv, hu1, one_mul], ?_⟩
    rw [χ.coeff_pow_asIdeal hv, mul_pow]
end GroundTheory.Global.HeckeCharacter
