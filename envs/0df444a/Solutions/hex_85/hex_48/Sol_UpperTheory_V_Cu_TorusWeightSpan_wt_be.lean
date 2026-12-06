-- Prove2me | solution 1 for UpperTheory.V.Cu.TorusWeightSpan.wt_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:36.687486+00:00
-- url     : https://prove2.me/submissions/75e002ce-91c5-4a72-9685-0adf601988cc

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan
namespace UpperTheory.V.Cu.TorusWeightSpan
theorem _root_.solution : ∀ i j : Fin 4, wt i j = wBe → i = 1 ∧ j = 2 := by decide
end UpperTheory.V.Cu.TorusWeightSpan
