-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS.algebraMap_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:08.294139+00:00
-- url     : https://prove2.me/submissions/a66aae6d-ff55-419f-a698-faa43943ea2e

import Mathlib
import Definitions.hex_e2.hex_70.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_GenSpaceFacts
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
import Definitions.hex_1c.hex_eb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_GenSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS
variable (k : Type*) [Field k] (n : ℕ)
variable {k n}
variable {B : Type*} [CommRing B] [Algebra k B]
theorem solution : algebraMap k (GenField k n) = genφ k n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
