-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.le_rpow_for_large_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:04:07.741587+00:00
-- url     : https://prove2.me/submissions/379248d5-2724-42b8-9918-b3ef3c0254af

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (θ : ℝ) (hθ : 0 < θ) (C : ℝ) : ∃ x0 : ℝ, ∀ x, x0 ≤ x → C ≤ x ^ θ := by
  exact Filter.eventually_atTop.1 ((tendsto_rpow_atTop hθ).eventually_ge_atTop C)
end Formalism.MainNotions.flipTwoThree
