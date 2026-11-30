-- Prove2me | solution 1 for GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:50.85071+00:00
-- url     : https://prove2.me/submissions/62fd9e2c-d923-4eb8-97d4-8de0bd51a10d

import Mathlib
import Definitions.hex_e2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostOne
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostOneStatement
import Theorems.hex_2a.hex_d4.Thm_GlobalTheory_noThree_of_atMostOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (th : ZMod n → Prop), 2 ≤ n → (∀ a b, th a → th b → a = b) → NoThree th ∧ ∃ i, ¬ th i := by
  first | exact @GlobalTheory.noThree_of_atMostOne | exact GlobalTheory.noThree_of_atMostOne | (intros; apply GlobalTheory.noThree_of_atMostOne <;> assumption)
end _root_.GlobalTheory.T
