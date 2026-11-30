-- Prove2me | solution 1 for GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostTwoInWindow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:16.281124+00:00
-- url     : https://prove2.me/submissions/061ea0ca-f6ea-455c-adac-e7d8fb923913

import Mathlib
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindow
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement
import Theorems.hex_c6.hex_32.Thm_GlobalTheory_noThree_of_windowTwo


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
theorem _root_.solution : ∀ {n : ℕ} (th : ZMod n → Prop) (L : ℕ), 3 ≤ L → WindowTwo th L → NoThree th ∧ ∃ i, ¬ th i := by
  first | exact @GlobalTheory.noThree_of_windowTwo | exact GlobalTheory.noThree_of_windowTwo | (intros; apply GlobalTheory.noThree_of_windowTwo <;> assumption)
end _root_.GlobalTheory.T
