-- Prove2me | solution 1 for LiCriterion.modulus_criterion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:06:42.053408+00:00
-- url     : https://prove2.me/submissions/d10cf653-1a85-4702-8035-10180c633b45

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Theorems.hex_22.hex_c0.Thm_LiCriterion_norm_sq_ineq_to_re
import Theorems.hex_67.hex_3e.Thm_LiCriterion_norm_sq_lt_norm_sq

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (ρ : ℂ) (hρ : ρ ≠ 0) : ‖1 - 1 / ρ‖ < 1 ↔ ρ.re > 1 / 2 := by
  have h1 : (1 : ℂ) - (1 : ℂ) / ρ = (ρ - 1) / ρ := by
    field_simp
  rw [h1, norm_div]
  have h2 : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [div_lt_one h2]
  have h3 : ‖ρ - 1‖ < ‖ρ‖ ↔ ‖ρ - 1‖ ^ 2 < ‖ρ‖ ^ 2 := by
    have h_nn1 : 0 ≤ ‖ρ - 1‖ := norm_nonneg _
    have h_nn2 : 0 ≤ ‖ρ‖ := norm_nonneg _
    exact norm_sq_lt_norm_sq h_nn1 h_nn2
  rw [h3]
  exact norm_sq_ineq_to_re ρ
end LiCriterion
