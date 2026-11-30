-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qa_subY_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:26.284884+00:00
-- url     : https://prove2.me/submissions/39393910-8520-4049-8ea4-b79808eb255d

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A : Type} [CommRing A] {r : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (a : A) : subY A r (C a) = C (C a) := by
  unfold subY
  exact aeval_C _ a
end Formalism.MainNotions.flipOneThree.Pf
