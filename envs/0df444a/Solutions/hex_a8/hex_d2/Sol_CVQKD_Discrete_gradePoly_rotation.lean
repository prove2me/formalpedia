-- Prove2me | solution 1 for CVQKD.Discrete.gradePoly_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:57.256173+00:00
-- url     : https://prove2.me/submissions/543a90bc-a5c8-4a0d-b444-f9c8b9d49ef9

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Theorems.hex_84.hex_1a.Thm_CVQKD_Discrete_gradePoly_vector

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
open MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (q : ℕ) (U : Matrix.unitaryGroup M ℂ) (x : Space M) :
    gradePoly q (secondQuantization U x) = linearSubstitution U (gradePoly q x) := by
  apply polynomialVector_injective
  rw [gradePoly_vector,← secondQuantization_polynomial,gradePoly_vector,photons,
    ← comp_apply,← secondQuantization_commutes_degreeProjection U (· = q),comp_apply]
