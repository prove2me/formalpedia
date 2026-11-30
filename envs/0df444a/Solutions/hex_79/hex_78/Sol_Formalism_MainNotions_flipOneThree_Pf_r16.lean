-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.r16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:19:45.492468+00:00
-- url     : https://prove2.me/submissions/8bed6c3d-c68b-414d-afad-a5a7d3d356e2

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (k Y Yb N La La' l l' ar a' b' : ℝ) (hk : 0 ≤ k) (hY : 0 ≤ Y) (hYb : 0 ≤ Yb) (hN : 0 ≤ N) (hb : 0 < b')
    (ha : ar ≤ a') (h2 : La' * l' ≤ 2 * (La * l)) (h : k * Y ^ 2 * Yb * N * La * l ≤ ar / b') :
    k * Y ^ 2 * (Yb / 2) * N * La' * l' ≤ a' / b' := by
  have hc : 0 ≤ k * Y ^ 2 * Yb * N / 2 := by positivity
  have := mul_le_mul_of_nonneg_left h2 hc
  calc k * Y ^ 2 * (Yb / 2) * N * La' * l' = k * Y ^ 2 * Yb * N / 2 * (La' * l') := by ring
    _ ≤ k * Y ^ 2 * Yb * N / 2 * (2 * (La * l)) := this
    _ = k * Y ^ 2 * Yb * N * La * l := by ring
    _ ≤ ar / b' := h
    _ ≤ a' / b' := div_le_div_of_nonneg_right ha hb.le
end Formalism.MainNotions.flipOneThree.Pf
