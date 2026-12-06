-- Prove2me | solution 2 for GlobalTheory.T.lowestKType_lieWord_normBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:02:54.53458+00:00
-- url     : https://prove2.me/submissions/f0837ed3-09ee-41f2-b66e-ca17bccd6607

import Mathlib
import Definitions.hex_8e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeLieWordNormBound
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_a3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeLieWordNormBoundStatement
import Theorems.hex_81.hex_d4.Thm_GlobalTheory_SepReal_lieBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LieBound := by
  first | exact @GlobalTheory.SepReal.lieBound | exact GlobalTheory.SepReal.lieBound | (intros; apply GlobalTheory.SepReal.lieBound <;> assumption)
end _root_.GlobalTheory.T
