-- Prove2me | solution 1 for GlobalTheory.T.mixed_cycle_read_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:48:24.52695+00:00
-- url     : https://prove2.me/submissions/92da3c63-bdeb-4ed7-8262-222dd88b263c

import Mathlib
import Definitions.hex_c9.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadCombination
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_b1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadCombinationStatement
import Theorems.hex_fe.hex_7f.Thm_GlobalTheory_CompanionTheory_MixZ_readComb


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
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.ReadComb := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.readComb | exact GlobalTheory.CompanionTheory.MixZ.readComb | (intros; apply GlobalTheory.CompanionTheory.MixZ.readComb <;> assumption)
end _root_.GlobalTheory.T
