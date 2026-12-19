-- Prove2me | solution 1 for CVQKD.Discrete.raisedGrade_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:30.422731+00:00
-- url     : https://prove2.me/submissions/dabda1c6-0cc4-4130-ba98-b38caf50c76d

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Theorems.hex_ae.hex_db.Thm_CVQKD_Discrete_copyRotation_pair
import Theorems.hex_a8.hex_d2.Thm_CVQKD_Discrete_gradePoly_rotation

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {M : Type*}

theorem solution (n q : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    raisedGrade n q (secondQuantization (copyRotation n U) x) =
    secondQuantization (copyRotation n U) (raisedGrade n q x) := by
  rw [raisedGrade_apply,gradePoly_rotation,raisedGrade_apply,secondQuantization_polynomial,
    map_mul (linearSubstitution _),copyRotation_pair]
