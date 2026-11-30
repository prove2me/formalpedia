-- Prove2me | solution 1 for SplitPath.monotone_trans_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:22:42.27729+00:00
-- url     : https://prove2.me/submissions/1c358f72-9e6b-4387-8178-3d3c2321d819

import Definitions.hex_87.hex_84.Def_Lean4_interpolate
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
import Theorems.hex_cf.hex_5c.Thm_unitIAux_double_pos_of_pos
import Theorems.hex_ba.hex_0f.Thm_unitIAux_double_sigma_pos_of_lt_one


set_option autoImplicit true
open scoped unitInterval
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitPath
namespace SplitPath
theorem _root_.solution {T : I} (hT₀ : 0 < T) (hT₁ : T < 1) : Monotone (trans_reparam T) := by
  intro x y hxy
  unfold trans_reparam
  split_ifs with h₁ h₂
  · exact (div_le_div_iff_of_pos_right (unitIAux.double_pos_of_pos hT₀)).mpr (Subtype.coe_le_coe.mpr hxy)
  · apply (div_le_div_iff₀ (unitIAux.double_pos_of_pos hT₀) (unitIAux.double_sigma_pos_of_lt_one hT₁)).mpr
    have : 0 ≤ (T : ℝ) * (↑y - ↑T) := mul_nonneg T.2.1 (by linarith)
    calc (x : ℝ) * (2 * (1 - ↑T))
      _ ≤  ↑T * (2 * (1 - ↑T))                    := mul_le_mul_of_nonneg_right h₁ (le_of_lt (unitIAux.double_sigma_pos_of_lt_one hT₁))
      _ ≤  ↑T * (2 * (1 - ↑T)) + ↑T * (↑y - ↑T)   := le_add_of_nonneg_right (mul_nonneg T.2.1 (by linarith))
      _ ≤ (1 + ↑y - 2 * ↑T)  * (2 * ↑T)           := by linarith
  · linarith [Subtype.coe_le_coe.mpr hxy]
  · apply (div_le_div_iff_of_pos_right (unitIAux.double_sigma_pos_of_lt_one hT₁)).mpr
    linarith [Subtype.coe_le_coe.mpr hxy]
end SplitPath
