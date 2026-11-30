-- Prove2me | solution 1 for SplitPath.first_trans_second_reparam_eq_self_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:22:41.595833+00:00
-- url     : https://prove2.me/submissions/838d721b-77c1-4af8-83cf-47d37c1a6c9f

import Definitions.hex_87.hex_84.Def_Lean4_interpolate
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_cf.hex_5c.Thm_unitIAux_double_pos_of_pos
import Theorems.hex_ba.hex_0f.Thm_unitIAux_double_sigma_pos_of_lt_one
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open scoped unitInterval
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitPath
namespace SplitPath
theorem _root_.solution (γ : Path x₀ x₁) (t : I) {T: I} (hT₀ : 0 < T) (hT₁ : T < 1) :
    γ t = ((FirstPart γ T).trans (SecondPart γ T)).reparam
    (fun t => ⟨trans_reparam T t, trans_reparam_mem_I t hT₀ hT₁⟩)
    (by continuity)
    (Subtype.ext $ trans_reparam_zero T) (Subtype.ext $ trans_reparam_one hT₁) t := by

  have hT_ne_zero : (T : ℝ) ≠ 0 := (lt_iff_le_and_ne.mp (Subtype.coe_lt_coe.mpr hT₀)).2.symm
  rw [Path.reparam]
  simp [Path.trans_apply, FirstPart, SecondPart, trans_reparam]
  split_ifs with h₁ h₂ h₂
  · congr
    apply Subtype.coe_inj.mp
    simp
    calc (t : ℝ)
      _ = t * 1 := (mul_one (t : ℝ)).symm
      _ = t * ((2 * T) / (2 * T)) := by rw [div_self (mul_ne_zero two_ne_zero hT_ne_zero)]
      _ = T * (2 * (t / (2 * T))) := by ring
  · exfalso
    have hT_lt_t : ↑T < ↑t := by
      simp at h₂
      calc (T : ℝ)
        _ = 1 * T                     := (one_mul (T : ℝ)).symm
        _ = (2⁻¹ * 2) * T             := by norm_num
        _ = 2⁻¹ * (2 * T)             := by ring
        _ < (t / (2 * T)) * (2 * T) := mul_lt_mul_of_pos_right h₂ (unitIAux.double_pos_of_pos hT₀)
        _ = t * ((2 * T) / (2 * T)) := by ring
        _ = t * 1                     := by rw [div_self (mul_ne_zero two_ne_zero hT_ne_zero)]
        _ = t                         := (mul_one (t : ℝ))
    exact not_le_of_gt hT_lt_t h₁
  · exfalso
    have : (1 + (t : ℝ) - 2 * ↑T) ≤ (1 - ↑T) := by
      rw [div_le_iff₀ (unitIAux.double_sigma_pos_of_lt_one hT₁)] at h₂
      simp at h₂
      simp [h₂]
    apply h₁ (Subtype.coe_le_coe.mp _)
    linarith
  · congr
    apply Subtype.coe_inj.mp
    simp
    calc (t : ℝ)
      _ = (1 + t - 2 * T) - 1 + 2 * T := by ring
      _ = (1 + t - 2 * T) * (2 * (1 - T)) / (2 * (1 - T)) - 1 + 2 * ↑T
            := by simp [mul_div_cancel_right₀ ((1 : ℝ) + t - 2 * T) (ne_of_gt (unitIAux.double_sigma_pos_of_lt_one hT₁))]
      _ = (1 - T) * (2 * ((1 + t - 2 * T) / (2 * (1 - T))) - 1) + T := by ring
end SplitPath
