-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.r15
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:50.931378+00:00
-- url     : https://prove2.me/submissions/8f924d4b-9327-4546-b638-f8ece9b81c62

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
theorem _root_.solution (Yb N La La' k : ℝ) (hYb : 0 ≤ Yb) (hN : 0 ≤ N) (h2 : La' ≤ 2 * La) (h : 2 * Yb * N * La < k) :
    2 * (Yb / 2) * N * La' < k := by
  have hc : 0 ≤ Yb * N := by positivity
  have := mul_le_mul_of_nonneg_left h2 hc
  calc 2 * (Yb / 2) * N * La' = Yb * N * La' := by ring
    _ ≤ Yb * N * (2 * La) := this
    _ = 2 * Yb * N * La := by ring
    _ < k := h
end Formalism.MainNotions.flipOneThree.Pf
