-- Prove2me | solution 1 for GlobalTheory.T.formalGroup_rootsOfUnity_typed_lieRanks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:12.634918+00:00
-- url     : https://prove2.me/submissions/36d842b0-8241-4b35-bffb-f51bb10a0f7b

import Mathlib
import Definitions.hex_f2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupRootsOfUnityTypedLieRanks
import Definitions.hex_59.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TypedPartSplitPrimes
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupRootsOfUnityTypedLieRanksStatement
import Theorems.hex_a9.hex_89.Thm_GlobalTheory_PrimePart_formalGroupTypes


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes.FormalGroupTypes := by
  first | exact @GlobalTheory.PrimePart.formalGroupTypes | exact GlobalTheory.PrimePart.formalGroupTypes | (intros; apply GlobalTheory.PrimePart.formalGroupTypes <;> assumption)
end _root_.GlobalTheory.T
