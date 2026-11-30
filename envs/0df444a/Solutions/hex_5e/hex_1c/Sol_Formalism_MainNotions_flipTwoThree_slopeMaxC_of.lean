-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slopeMaxC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:32.673845+00:00
-- url     : https://prove2.me/submissions/9e5f0a57-ea6b-4da2-aff8-32b90ceadb90

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (hS : ShortDual D) (hG : SlopeMaxGiven D) : SlopeMaxC D := fun u hu => hG u hu (fun c => hS u c (hu.latT c))
end Formalism.MainNotions.flipTwoThree
