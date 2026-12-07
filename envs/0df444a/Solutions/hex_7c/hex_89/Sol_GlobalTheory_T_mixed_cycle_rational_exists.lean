-- Prove2me | solution 1 for GlobalTheory.T.mixed_cycle_rational_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:30.752734+00:00
-- url     : https://prove2.me/submissions/e920a5c0-56ff-4470-b5ca-7a747456563f

import Mathlib
import Definitions.hex_c0.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExists
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_4f.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExistsStatement
import Theorems.hex_c8.hex_cf.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_existsRat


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
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.ExistsRat := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.ExRat.existsRat | exact GlobalTheory.CompanionTheory.MixZ.ExRat.existsRat | (intros; apply GlobalTheory.CompanionTheory.MixZ.ExRat.existsRat <;> assumption)
end _root_.GlobalTheory.T
