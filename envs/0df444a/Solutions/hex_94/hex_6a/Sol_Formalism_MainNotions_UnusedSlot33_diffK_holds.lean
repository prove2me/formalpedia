-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.diffK_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:03:36.144183+00:00
-- url     : https://prove2.me/submissions/6d9b499e-c58e-4944-9747-40667723fa8e

import Mathlib
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_a9.hex_70.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightHolds
import Theorems.hex_7d.hex_95.Thm_Formalism_MainNotions_UnusedSlot33_HK_diffK_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : DiffK D := HK.diffK_holds D.host
end Formalism.MainNotions.UnusedSlot33
