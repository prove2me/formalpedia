-- Prove2me | solution 1 for SplitProperties.trans_first_part_of_second_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:28:48.506852+00:00
-- url     : https://prove2.me/submissions/66867ec3-eedb-410f-af3f-ef4623890bf9

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
import Theorems.hex_9e.hex_50.Thm_P2M_SplitProperties_AuxEqualities_h__de571b179fd8
import Theorems.hex_df.hex_83.Thm_P2M_SplitProperties_AuxEqualities_e__f8e0bc35aed9
import Theorems.hex_e0.hex_8b.Thm_P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
import Theorems.hex_7c.hex_2c.Thm_P2M_SplitProperties_AuxEqualities_e__bfe5f494b9d6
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
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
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
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}
open AuxEqualities
namespace SplitProperties
theorem _root_.solution (γ₁: Dipath x₀ x₁) (γ₂ : Dipath x₁ x₂) (n : ℕ) (t : I) :
  (FirstPart
    (SecondPart (γ₁.trans γ₂) (Fraction.ofPos $ Nat.succ_pos (n.succ + n.succ).succ))
    (Fraction (Nat.succ_pos (n + n).succ.succ) (le_of_lt (Nat.lt_succ_self ((n + n).succ.succ))))
   ) t
  =
  ((SecondPart γ₁ (Fraction.ofPos (Nat.succ_pos n.succ)))).trans
   (FirstPart γ₂ (Fraction (Nat.succ_pos n.succ) (Nat.le_succ n.succ))) t := by
  rw [first_part_apply, second_part_apply, Dipath.trans_apply, Dipath.trans_apply]
  have : (n : ℝ) + ↑n + 2 + 1 = ↑n + ↑n + 1 + 1 + 1 := by ring
  split_ifs with h ht ht
  · rw [second_part_apply]
    apply congr_arg
    simp
    rw [e₃, mul_comm _ (t : ℝ), mul_div]
    rw [mul_comm (_/_) (_/_)]
    rw [this]
    rw [div_mul_div_cancel₀ (h₇ n)]
    rw [e₆]
    rw [e₅]
    ring
  · exfalso
    revert h
    apply not_le.mpr
    simp
    rw [e₃]
    rw [mul_comm _ (t : ℝ)]
    rw [mul_div]
    rw [mul_comm (_/_) (_/_)]
    rw [this]
    rw [div_mul_div_cancel₀ (h₇ n)]
    apply (mul_lt_mul_iff_of_pos_left (show 0 < (2 : ℝ) by norm_num)).mp
    rw [e₅]
    apply (lt_div_iff₀ (show (n + 1 + 1 : ℝ) > 0 by linarith [h₂ n])).mpr
    norm_num
    push_neg at ht
    calc (n + 1 : ℝ)
      _ = 1 * (n + 1 : ℝ) := by rw [one_mul]
      _ = (2⁻¹ * 2) * (n + 1 : ℝ) := by norm_num
      _ = 2⁻¹ * (n + n + 1 + 1 : ℝ) := by ring
      _ = 1/2 * (n + n + 1 + 1 : ℝ) := by rw [one_div]
      _ < t * (n + n + 1 + 1 : ℝ) := mul_lt_mul_of_pos_right ht (by linarith [h₂ n])
  · exfalso
    revert h
    apply imp_false.mpr
    apply not_not.mpr
    simp
    rw [e₃, mul_comm _ (t : ℝ), mul_div, mul_comm (_/_) (_/_)]
    rw [this]
    rw [div_mul_div_cancel₀ (h₇ n)]
    apply (mul_le_mul_iff_of_pos_left (show 0 < (2 : ℝ) by norm_num)).mp
    rw [e₅]
    apply (div_le_iff₀ (show (n + 1 + 1 : ℝ) > 0 by linarith [h₂ n])).mpr
    norm_num
    calc ↑t * (n + n + 1 + 1 : ℝ)
      _ ≤ 1/2 * (n + n + 1 + 1 : ℝ) := mul_le_mul_of_nonneg_right ht (le_of_lt (by linarith [h₂ n]))
      _ = (1/2 * 2) * (n + 1 : ℝ)   := by ring
      _ = 1 * (n + 1 : ℝ)           := by rw [div_mul_cancel₀ (1 : ℝ) (show (2 : ℝ) ≠ 0 by norm_num)]
      _ = (n + 1 : ℝ)               := by rw [one_mul]
  · rw [first_part_apply]
    apply congr_arg
    simp
    rw [e₃]
    rw [mul_comm _ (t : ℝ)]
    rw [mul_div]
    rw [mul_comm (_/_) (_/_)]
    rw [this]
    rw [div_mul_div_cancel₀ (h₇ n)]
    rw [e₅]
    nth_rewrite 6 [←div_self (h₃ n)]
    ring
end SplitProperties
