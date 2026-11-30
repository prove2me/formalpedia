-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.ev_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:41:06.28216+00:00
-- url     : https://prove2.me/submissions/a26a0ac2-1aae-4a63-a809-bfab5dde0422

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (c α β : ℝ) (h : α < β) : ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ x ^ β := by
  have h1 := (tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop c
  filter_upwards [h1, eventually_gt_atTop 0] with x hx h0
  calc c * x ^ α ≤ x ^ (β - α) * x ^ α := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg h0.le _)
    _ = x ^ β := by rw [← Real.rpow_add h0]; congr 1; ring
end Formalism.MainNotions.AuxBlock8.Pf
