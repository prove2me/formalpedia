-- Prove2me | solution 1 for LiCriterion.liSummand_pairedZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:43.720301+00:00
-- url     : https://prove2.me/submissions/675f95c4-23e1-4718-abe9-f133732da62f

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_22.hex_84.Thm_LiCriterion_one_sub_inv_mul_one_sub_inv_one_sub
import Theorems.hex_60.hex_b1.Thm_LiCriterion_one_sub_inv_ne_zero

set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (n : ℕ) (ρ : NontrivialZero) :
    liSummand n (pairedZero ρ) = 1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1) := by
  have hw : (1 : ℂ) - 1 / ρ.val ≠ 0 := one_sub_inv_ne_zero ρ
  have hinv : (1 : ℂ) - 1 / (pairedZero ρ).val = (1 - 1 / ρ.val)⁻¹ := by
    rw [pairedZero_val]
    field_simp
    linear_combination (one_sub_inv_mul_one_sub_inv_one_sub ρ)
  rw [liSummand, hinv, inv_zpow, zpow_neg, inv_inv]
end LiCriterion
