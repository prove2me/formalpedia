-- Prove2me | solution 1 for GlobalTheory.T.strictInterlace_ganGrossPrasad_big_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:18.234222+00:00
-- url     : https://prove2.me/submissions/ff02a311-15fa-4f60-b4e7-597992ec1291

import Mathlib
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmall
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmallStatement
import Theorems.hex_d7.hex_0a.Thm_GlobalTheory_StrictInterlace_interlace_big_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Sizes) (Q : Entries S), Q.Good → GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries.Interlace Q.bigPar Q.smallPar := by
  first | exact @GlobalTheory.StrictInterlace.interlace_big_small | exact GlobalTheory.StrictInterlace.interlace_big_small | (intros; apply GlobalTheory.StrictInterlace.interlace_big_small <;> assumption)
end _root_.GlobalTheory.T
