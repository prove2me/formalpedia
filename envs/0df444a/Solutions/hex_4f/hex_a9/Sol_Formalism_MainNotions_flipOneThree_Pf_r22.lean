-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.r22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:14.873133+00:00
-- url     : https://prove2.me/submissions/41ff717c-36c7-4bd2-abf0-4c7c92c49e41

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
theorem _root_.solution (CH CH1 G L L' Dp : ℝ) (hCH1 : 0 ≤ CH1) (hCH : 2 * CH1 ≤ CH) (hG : 0 ≤ G) (hL : 0 ≤ L) (h2 : L' ≤ 2 * L)
    (h : CH * G * L ≤ Dp) : CH1 * G * L' ≤ Dp := by
  have a1 : CH1 * G * L' ≤ CH1 * G * (2 * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have a2 : 2 * CH1 * (G * L) ≤ CH * (G * L) := mul_le_mul_of_nonneg_right hCH (by positivity)
  calc CH1 * G * L' ≤ CH1 * G * (2 * L) := a1
    _ = 2 * CH1 * (G * L) := by ring
    _ ≤ CH * (G * L) := a2
    _ = CH * G * L := by ring
    _ ≤ Dp := h
end Formalism.MainNotions.flipOneThree.Pf
