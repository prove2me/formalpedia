-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.qa_subY_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:01.284621+00:00
-- url     : https://prove2.me/submissions/78f3470e-3a87-4415-8a26-e45a4543dbc1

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
theorem solution (a : A) : subY A r (C a) = C (C a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
