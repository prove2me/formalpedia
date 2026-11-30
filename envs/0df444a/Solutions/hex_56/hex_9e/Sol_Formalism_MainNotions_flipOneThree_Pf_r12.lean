-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.r12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:47.220071+00:00
-- url     : https://prove2.me/submissions/99e316f2-3dea-45a4-9ec9-8fa0d7965663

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
theorem _root_.solution (Yb N La La' b' k w : ℝ) (hYb : 0 ≤ Yb) (hN : 0 ≤ N) (hb : 0 ≤ b') (hk : 0 < k) (h2 : La' ≤ 2 * La)
    (h : Yb * N * La * b' / k ≤ w) : Yb / 2 * N * La' * b' / k ≤ w := by
  have hc : 0 ≤ Yb * N * b' / k := by positivity
  have := mul_le_mul_of_nonneg_left (by linarith : La' / 2 ≤ La) hc
  calc Yb / 2 * N * La' * b' / k = Yb * N * b' / k * (La' / 2) := by ring
    _ ≤ Yb * N * b' / k * La := this
    _ = Yb * N * La * b' / k := by ring
    _ ≤ w := h
end Formalism.MainNotions.flipOneThree.Pf
