-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_not_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:24.185889+00:00
-- url     : https://prove2.me/submissions/e4835cf0-62cc-4165-b987-6ef187505ea9

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_6f.hex_73.Thm_GroundTheory_Global_HeckeCharacter_exists_LFunction_continuation
import Theorems.hex_f4.hex_73.Thm_GroundTheory_Global_HeckeCharacter_exists_LFunction_continuation_of_forall
import Theorems.hex_44.hex_c5.Thm_GroundTheory_Global_HeckeCharacter_one_le_norm_dedekindZeta_pow_mul
import Theorems.hex_f8.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_pow_toIdele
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
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (t : ℝ)
    (hsq : ¬ ∀ x : IdeleGroup K,
      ((χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I)) ^ 2 = 1)
    {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g (1 + t * I))
    (hgL : ∀ᶠ s in 𝓝 (1 + t * I), 1 < s.re → g s = χ.LFunction s) :
    g (1 + t * I) ≠ 0 := by
  intro h0
  set p : ℂ := 1 + t * I with hp
  set q : ℂ := 1 + 2 * t * I with hq

  obtain ⟨G₂, hG₂, hG₂L⟩ : ∃ G₂ : ℂ → ℂ, DifferentiableAt ℂ G₂ q ∧
      ∀ s : ℂ, 1 < s.re → G₂ s = (χ ^ 2).LFunction s := by
    by_cases hτ : ∃ τ : ℝ, ∀ x : IdeleGroup K,
        ((χ ^ 2).toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)
    · obtain ⟨τ, hτ⟩ := hτ
      obtain ⟨G₂, hd, hL, -⟩ := (χ ^ 2).exists_LFunction_continuation_of_forall hτ
      have hne : q ≠ 1 - (τ : ℂ) * I := by
        intro hqτ
        have him := congrArg im hqτ
        simp [hq] at him
        apply hsq
        intro x
        have hm : ((ideleModule K x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (ideleModule K x).2.ne'
        rw [mul_pow, ← Circle.coe_pow, ← pow_toIdele, hτ x, ← cpow_nat_mul, ← cpow_add _ _ hm]
        rw [show (τ : ℂ) * I + ((2 : ℕ) : ℂ) * ((t : ℂ) * I) = ((τ + 2 * t : ℝ) : ℂ) * I by
          push_cast; ring]
        rw [show τ + 2 * t = 0 by linarith, ofReal_zero, zero_mul, cpow_zero]
      exact ⟨G₂, hd.differentiableAt (isOpen_compl_singleton.mem_nhds hne), hL⟩
    · obtain ⟨G₂, hd, hL⟩ := (χ ^ 2).exists_LFunction_continuation hτ
      exact ⟨G₂, hd q, hL⟩

  have hφ : ∀ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ) + c) (𝓝 0) (𝓝 c) := fun c ↦ by
    have : Tendsto (fun x : ℝ ↦ (x : ℂ) + c) (𝓝 0) (𝓝 ((0 : ℝ) + c)) :=
      ((continuous_ofReal.add continuous_const).tendsto 0)
    rwa [ofReal_zero, zero_add] at this
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, g (x + p) = χ.LFunction (x + p) := by
    filter_upwards [((hφ p).eventually hgL).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with x hx hxpos
    exact hx (by simpa [hp] using hxpos)

  have H₀ : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun x : ℝ ↦
      dedekindZeta K ((1 + x : ℝ) : ℂ) ^ 3 * g (x + p) ^ 4 * G₂ (x + q) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxpos
    have hxpos' : 0 < x := hxpos
    have e1 : ((1 + x : ℝ) : ℂ) + t * I = x + p := by rw [hp]; push_cast; ring
    have e2 : ((1 + x : ℝ) : ℂ) + 2 * t * I = x + q := by rw [hq]; push_cast; ring
    have hre : 1 < ((x : ℂ) + q).re := by simp [hq, hxpos']
    have := χ.one_le_norm_dedekindZeta_pow_mul (σ := 1 + x) (by linarith) t
    rw [e1, e2] at this
    rw [norm_one, hx, hG₂L _ hre]
    exact this

  have HZ : (fun x : ℝ ↦ dedekindZeta K ((1 + x : ℝ) : ℂ)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap
    have hb : (fun x : ℝ ↦ (x : ℂ) * dedekindZeta K ((1 + x : ℝ) : ℂ)) =O[𝓝[>] 0]
        fun _ ↦ (1 : ℂ) := by
      refine (h.isBigO_one ℂ).congr_left fun x ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    refine (isBigO_mul_iff_isBigO_div ?_).1 hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.2 (ne_of_gt hx)

  have HL : (fun x : ℝ ↦ g (x + p)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
    have hd : DifferentiableAt ℂ (fun z ↦ g (z + p)) 0 := by
      have : DifferentiableAt ℂ g (0 + p) := by rwa [zero_add]
      exact this.comp (0 : ℂ) (differentiableAt_id.add_const p)
    have h1 := hd.isBigO_sub
    rw [← ofReal_zero] at h1
    have h2 := (isBigO_comp_ofReal_nhds h1).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [ofReal_zero, zero_add, h0, sub_zero] using h2

  have H₂ : (fun x : ℝ ↦ G₂ (x + q)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) :=
    ((hG₂.continuousAt.tendsto.comp (hφ q)).isBigO_one ℂ).mono nhdsWithin_le_nhds
  have help (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · rw [ofReal_zero, zero_pow (by norm_num), mul_zero, mul_one]
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ <| pow_ne_zero 3 (ofReal_ne_zero.mpr h), one_mul, mul_one]
  have H := ((HZ.pow 3).mul (HL.pow 4)).mul H₂
  simp only [help] at H
  replace H := (H₀.trans H).norm_right
  simp only [norm_real] at H
  exact isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds
end GroundTheory.Global.HeckeCharacter
