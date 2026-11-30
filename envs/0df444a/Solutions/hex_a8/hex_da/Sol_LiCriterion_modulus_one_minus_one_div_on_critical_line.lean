-- Prove2me | solution 1 for LiCriterion.modulus_one_minus_one_div_on_critical_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:10.91242+00:00
-- url     : https://prove2.me/submissions/883f4e44-46ed-4ec5-8e8d-cba8c6ffadc2

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_28.hex_97.Thm_LiCriterion_norm_sq_eq_to_re_half


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (ρ : ℂ) (hρ : ρ ≠ 0) :
    ρ.re = 1/2 → ‖1 - 1/ρ‖ = 1 := by
  intro h_half
  -- We'll show ‖1 - 1/ρ‖² = 1
  have h_sq : ‖1 - 1/ρ‖^2 = 1 := by
    -- Rewrite: 1 - 1/ρ = (ρ - 1)/ρ
    have h_eq : (1 : ℂ) - 1/ρ = (ρ - 1)/ρ := by field_simp
    rw [h_eq, norm_div]
    -- Need: ‖ρ - 1‖ / ‖ρ‖ squared equals 1
    rw [div_pow]
    -- Need: ‖ρ - 1‖² / ‖ρ‖² = 1, i.e., ‖ρ - 1‖² = ‖ρ‖²
    have h_eq_sq : ‖ρ - 1‖^2 = ‖ρ‖^2 := (norm_sq_eq_to_re_half ρ).mpr h_half
    rw [h_eq_sq]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hρ))
  -- From ‖w‖² = 1, deduce ‖w‖ = 1 (since norm is non-negative)
  have h_norm_pos : 0 < ‖1 - 1/ρ‖ := by
    by_contra h_neg
    push Not at h_neg
    have h_zero : ‖1 - 1/ρ‖ = 0 := le_antisymm h_neg (norm_nonneg _)
    rw [h_zero, zero_pow two_ne_zero] at h_sq
    norm_num at h_sq
  have h_pos_ne_neg : ‖1 - 1/ρ‖ ≠ -1 := ne_of_gt (by linarith : -1 < ‖1 - 1/ρ‖)
  exact sq_eq_one_iff.mp h_sq |>.resolve_right h_pos_ne_neg
end LiCriterion
