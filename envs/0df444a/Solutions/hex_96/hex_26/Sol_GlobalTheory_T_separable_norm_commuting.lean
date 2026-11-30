-- Prove2me | solution 1 for GlobalTheory.T.separable_norm_commuting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:26.128805+00:00
-- url     : https://prove2.me/submissions/5daacfab-4016-4eb6-82be-d8bacc92ad61

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommuting
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommutingStatement
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_CompanionTheory_Centraliser_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.A1 := by
  first | exact @GlobalTheory.CompanionTheory.Centraliser.a1 | exact GlobalTheory.CompanionTheory.Centraliser.a1 | (intros; apply GlobalTheory.CompanionTheory.Centraliser.a1 <;> assumption)
end _root_.GlobalTheory.T
