-- Prove2me | solution 1 for GlobalTheory.T.integralBasisUnramified_of_d0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:30.717178+00:00
-- url     : https://prove2.me/submissions/6a5dbbda-f427-4d30-82f8-fb06d43ab6fa

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartBStatement
import Theorems.hex_90.hex_e0.Thm_GlobalTheory_CompanionTheory_Unram_unramifiedDictionary_part_b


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
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.D0a → PositivityTheory.Rg.Tf.Loc.IntegralBasisUnramified := by
  first | exact @GlobalTheory.CompanionTheory.Unram.unramifiedDictionary_part_b | exact GlobalTheory.CompanionTheory.Unram.unramifiedDictionary_part_b | (intros; apply GlobalTheory.CompanionTheory.Unram.unramifiedDictionary_part_b <;> assumption)
end _root_.GlobalTheory.T
