-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas.tabDiag_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:34.50275+00:00
-- url     : https://prove2.me/submissions/1f8cfa5a-ef85-4287-b0c7-7b34c7cfe968

import Mathlib
import Definitions.hex_3a.hex_97.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementA
import Definitions.hex_df.hex_e1.Def_Lemmata_GeneralBFactRightFurther_Imports
import Definitions.hex_d1.hex_f1.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LinearIndependentOfLead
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
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas
variable {n C : ℕ}
theorem solution (T : Fin C → Finset (Fin n)) : tabDiag T = ∑ c, colDiag (T c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
