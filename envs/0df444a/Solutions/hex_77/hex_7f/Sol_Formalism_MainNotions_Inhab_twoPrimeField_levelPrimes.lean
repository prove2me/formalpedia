-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_levelPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:02.436674+00:00
-- url     : https://prove2.me/submissions/d8c8d112-90f1-4554-be3a-70dc1f42a2be

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) : (host2 B u0 ex).levelPrimes =
    {B.g0, B.g1, B.pde, B.pde'} ∪ ex.filter (fun p => Nat.Coprime p B.QS) := rfl
end Formalism.MainNotions.Inhab
