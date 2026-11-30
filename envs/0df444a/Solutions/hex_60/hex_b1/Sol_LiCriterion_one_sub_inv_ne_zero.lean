-- Prove2me | solution 1 for LiCriterion.one_sub_inv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:58.934327+00:00
-- url     : https://prove2.me/submissions/40174bbd-5072-49d9-a04d-a41db5715851

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_22.hex_84.Thm_LiCriterion_one_sub_inv_mul_one_sub_inv_one_sub

set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (ρ : NontrivialZero) : (1 : ℂ) - 1 / ρ.val ≠ 0 := by
  intro h
  have := one_sub_inv_mul_one_sub_inv_one_sub ρ
  rw [h, zero_mul] at this
  exact zero_ne_one this
end LiCriterion
