-- Prove2me | solution 1 for Nikodym.Params.sum_inv_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:43.439834+00:00
-- url     : https://prove2.me/submissions/a5808cce-67e7-49f4-8514-f0903bae5273

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h : ℕ} (hh : 1 ≤ h) :
    ∑ i ∈ Ico 1 h, ((2 : ℝ)⁻¹) ^ i = 1 - (2⁻¹) ^ (h - 1) := by
  have hx : (2 : ℝ)⁻¹ ≠ 1 := by norm_num
  rw [geom_sum_Ico' hx hh]
  have hden : (1 : ℝ) - (2 : ℝ)⁻¹ = 2⁻¹ := by norm_num
  rw [pow_one, hden]
  have : ((2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ ^ h) / (2 : ℝ)⁻¹ =
      1 - 2 * ((2 : ℝ)⁻¹) ^ h := by
    field
  rw [this]
  have : 2 * ((2 : ℝ)⁻¹) ^ h = ((2 : ℝ)⁻¹) ^ (h - 1) := by
    nth_rw 1 [show h = h - 1 + 1 from (Nat.sub_add_cancel hh).symm]
    rw [pow_succ]
    ring
  rw [this]
end Nikodym.Params
