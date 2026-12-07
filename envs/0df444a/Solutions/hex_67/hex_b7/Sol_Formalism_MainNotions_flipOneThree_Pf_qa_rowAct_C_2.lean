-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.qa_rowAct_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:05:01.206846+00:00
-- url     : https://prove2.me/submissions/9923e757-b460-4e14-acb7-8eebf7a8267d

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
theorem solution {R : Type} [CommRing R] {k n : ℕ} (g : Matrix (Fin k) (Fin k) R) (c : R) :
    rowAct R (n := n) g (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
