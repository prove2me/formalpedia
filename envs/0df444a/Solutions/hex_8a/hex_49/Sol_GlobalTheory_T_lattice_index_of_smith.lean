-- Prove2me | solution 1 for GlobalTheory.T.lattice_index_of_smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:25.091472+00:00
-- url     : https://prove2.me/submissions/60773f52-ee36-4377-b103-6af9574b0c45

import Mathlib
import Definitions.hex_b0.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmith
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmithStatement
import Theorems.hex_c5.hex_97.Thm_GlobalTheory_CompanionTheory_InertIndex_latIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Smith → LatIndex := by
  first | exact @GlobalTheory.CompanionTheory.InertIndex.latIndex | exact GlobalTheory.CompanionTheory.InertIndex.latIndex | (intros; apply GlobalTheory.CompanionTheory.InertIndex.latIndex <;> assumption)
end _root_.GlobalTheory.T
