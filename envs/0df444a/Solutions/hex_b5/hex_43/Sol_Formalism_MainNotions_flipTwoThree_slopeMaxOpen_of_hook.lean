-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slopeMaxOpen_of_hook
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:41.123042+00:00
-- url     : https://prove2.me/submissions/9145c93f-adb4-413f-96f4-c37e986f22e9

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_3f.hex_1e.Thm_Formalism_MainNotions_flipTwoThree_slopeMaxOpen_of_hook_two_le_v
import Theorems.hex_5c.hex_4b.Thm_Formalism_MainNotions_flipTwoThree_two_le_half_rootDiscr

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hH : HookBound) (D : D7) (hR : SlopeMaxC D) : SlopeMaxOpenPart D 4 := slopeMaxOpen_of_hook_two_le_v hH D (two_le_half_rootDiscr D) hR
end Formalism.MainNotions.flipTwoThree
