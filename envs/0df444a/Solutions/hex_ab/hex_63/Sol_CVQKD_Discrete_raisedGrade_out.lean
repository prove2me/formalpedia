-- Prove2me | solution 1 for CVQKD.Discrete.raisedGrade_out
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:42:51.092827+00:00
-- url     : https://prove2.me/submissions/e3f58fd5-0135-46fa-9dab-01cb84f461b2

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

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

theorem solution (n q : ℕ) (P : ℕ → Prop) (x : Space (ABModes n)) :
    photons (ABModes n) P (raisedGrade n q x) = if P (q+2) then raisedGrade n q x else 0 := by
  rw [raisedGrade_apply,photons,homogeneous_vector_projection
    ((radialPair_homogeneous n).mul (gradePoly_homogeneous q x)) P,add_comm 2]
