-- Prove2me | solution 2 for GlobalTheory.T.pairsAmplitudeBound_of_typeBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:50.605758+00:00
-- url     : https://prove2.me/submissions/ff58803d-6ef2-4dd6-848e-6779ec0888d4

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairsAmplitudeBoundOfTypeBound
import Mathlib
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TermSumBoundOfPairsAmplitude
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairsAmplitudeBoundOfTypeBoundStatement
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_Core_Deg_pairsDegOfType_holds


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
theorem _root_.solution : GlobalTheory.Core.Deg.PairsDegOfType := by
  first | exact @GlobalTheory.Core.Deg.pairsDegOfType_holds | exact GlobalTheory.Core.Deg.pairsDegOfType_holds | (intros; apply GlobalTheory.Core.Deg.pairsDegOfType_holds <;> assumption)
end _root_.GlobalTheory.T
