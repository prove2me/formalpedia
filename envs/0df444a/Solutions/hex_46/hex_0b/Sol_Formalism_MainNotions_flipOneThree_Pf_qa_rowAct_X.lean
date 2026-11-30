-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qa_rowAct_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:41.048074+00:00
-- url     : https://prove2.me/submissions/eaa01f2d-d340-4127-84cb-4db1a40fffc9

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
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {R : Type} [CommRing R] {k n : ℕ} (g : Matrix (Fin k) (Fin k) R) (x : Fin k × Fin n) :
    rowAct R g (X x) = ∑ b : Fin k, C (g x.1 b) * X (b, x.2) := by
  unfold rowAct
  exact aeval_X _ x
end Formalism.MainNotions.flipOneThree.Pf
