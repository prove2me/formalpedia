-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.r19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:12.350034+00:00
-- url     : https://prove2.me/submissions/763ba6db-0d6e-4e19-a802-ff3464756102

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius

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
theorem _root_.solution (CH CH1 N La La' k : ℝ) (hCH1 : 0 ≤ CH1) (hCH : 4 * CH1 ≤ CH) (hN : 0 ≤ N) (hLa0 : 0 ≤ La')
    (h2 : La' ≤ 2 * La) (h : CH * N * La ^ 2 ≤ k) : CH1 * N * La' ^ 2 ≤ k := by
  have a1 : La' ^ 2 ≤ (2 * La) ^ 2 := pow_le_pow_left₀ hLa0 h2 2
  have a2 : CH1 * N * La' ^ 2 ≤ CH1 * N * (2 * La) ^ 2 := mul_le_mul_of_nonneg_left a1 (by positivity)
  have a3 : 4 * CH1 * (N * La ^ 2) ≤ CH * (N * La ^ 2) := mul_le_mul_of_nonneg_right hCH (by positivity)
  calc CH1 * N * La' ^ 2 ≤ CH1 * N * (2 * La) ^ 2 := a2
    _ = 4 * CH1 * (N * La ^ 2) := by ring
    _ ≤ CH * (N * La ^ 2) := a3
    _ = CH * N * La ^ 2 := by ring
    _ ≤ k := h
end Formalism.MainNotions.flipOneThree.Pf
