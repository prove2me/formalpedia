-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restDirQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:25.17735+00:00
-- url     : https://prove2.me/submissions/7467a2d5-b8b3-4960-bb3f-f779afb6af96

import Definitions.hex_38.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOf
import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (h1 : RestLvlDim C0 CE1 CE2 X) (h2 : RestSumSpan C0 CE1 CE2 X) : RestDirQ C0 CE1 CE2 X :=
  fun aTop hT aPlus hP b hk =>
    (Finset.sum_le_sum fun x hx => h1 aTop hT aPlus hP b hk x hx).trans (h2 aTop hT aPlus hP b hk)
end Formalism.MainNotions.G.SymmetricFormBlocks
