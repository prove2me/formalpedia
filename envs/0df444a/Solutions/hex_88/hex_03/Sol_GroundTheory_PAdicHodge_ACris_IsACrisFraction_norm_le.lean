-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.IsACrisFraction.norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:46.633372+00:00
-- url     : https://prove2.me/submissions/38db56f2-3565-4be0-b4ff-d636a4b43cf6

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_50.hex_98.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_exists_norm_eq_zpow
import Theorems.hex_d3.hex_17.Thm_GroundTheory_PAdicHodge_ACris_inv_p_lt_one
import Theorems.hex_b6.hex_9a.Thm_GroundTheory_PAdicHodge_ACris_inv_p_pos
import Theorems.hex_0e.hex_c0.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
namespace IsACrisFraction
theorem _root_.solution {y : PadicAlgCl p} (hy : IsACrisFraction y) (h1 : ‖y‖ < 1) :
    ‖y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]; exact norm_nonneg _
  obtain ⟨D, hD⟩ := hy.exists_norm_eq_zpow hy0
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [norm_p_algCl]; exact inv_p_pos
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := by rw [norm_p_algCl]; exact inv_p_lt_one.le
  rw [hD]
  by_cases hD1 : 1 ≤ D
  · exact (zpow_le_zpow_right_of_le_one₀ hp0 hp1 hD1).trans_eq (zpow_one _)
  · exfalso
    have : (1 : ℝ) ≤ ‖(p : PadicAlgCl p)‖ ^ D := by
      rw [← zpow_zero ‖(p : PadicAlgCl p)‖]
      exact zpow_le_zpow_right_of_le_one₀ hp0 hp1 (by omega)
    rw [← hD] at this
    linarith
end IsACrisFraction
end GroundTheory.PAdicHodge.ACris
