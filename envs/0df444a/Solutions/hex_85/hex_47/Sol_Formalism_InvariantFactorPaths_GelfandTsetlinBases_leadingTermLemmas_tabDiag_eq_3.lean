-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas.tabDiag_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:12.401499+00:00
-- url     : https://prove2.me/submissions/0024534e-5611-4b8b-9e5e-ce7bf6659d65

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tabDiag; try unfold colDiag; first | rfl | omega | ring | norm_num | simp_all | grind)
