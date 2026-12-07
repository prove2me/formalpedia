-- Prove2me | solution 1 for GlobalTheory.T.mixed_cycle_read_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:17.540677+00:00
-- url     : https://prove2.me/submissions/b32808df-aabc-40f4-9b3c-3aacb6b16891

import Mathlib
import Definitions.hex_24.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExists
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_6c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExistsStatement
import Theorems.hex_78.hex_28.Thm_GlobalTheory_CompanionTheory_MixZ_existsRead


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
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.ExistsRead := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.existsRead | exact GlobalTheory.CompanionTheory.MixZ.existsRead | (intros; apply GlobalTheory.CompanionTheory.MixZ.existsRead <;> assumption)
end _root_.GlobalTheory.T
