-- Prove2me | solution 2 for GlobalTheory.Published.discreteSeriesUpqUnique_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:14.907689+00:00
-- url     : https://prove2.me/submissions/dbcfa931-235e-41b0-9170-9e25062bdd59

import Mathlib
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.Published
theorem solution : DiscreteSeriesUpqUnique ↔ GlobalTheory.Dec.DSUnique := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold DiscreteSeriesUpqUnique; try unfold GlobalTheory.Dec.DSUnique; first | tauto | simp_all | grind | aesop)
