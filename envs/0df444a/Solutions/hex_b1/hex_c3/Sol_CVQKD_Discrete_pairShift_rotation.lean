-- Prove2me | solution 1 for CVQKD.Discrete.pairShift_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:09.420403+00:00
-- url     : https://prove2.me/submissions/e352591d-6c39-439d-a7b4-aaa5cce3a519

import Definitions.hex_8e.hex_99.Def_CVQKD_Discrete_Radial_Damping
import Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Theorems.hex_3c.hex_00.Thm_CVQKD_Discrete_dampedRaise_injective
import Theorems.hex_2d.hex_4f.Thm_CVQKD_Discrete_dampedRaise_intertwines
import Theorems.hex_3d.hex_6a.Thm_CVQKD_Discrete_polarShift_intertwines
import Theorems.hex_94.hex_c4.Thm_CVQKD_Discrete_raisedGrade_rotation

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
variable {n : ℕ} (hn : 0 < n)
include hn

theorem solution (U : ModeUnitary n) (x : Space (ABModes n)) :
    pairShift n (referenceAction n U x) = referenceAction n U (pairShift n x) := by
  let V : Space (ABModes n) →L[ℂ] Space (ABModes n) := referenceAction n U
  have hh : dampedRaise n ∘L V = V ∘L dampedRaise n :=
    dampedRaise_intertwines n V V (fun q => raisedGrade_rotation n q U)
  have he : dampedRaise n ∘L adjoint V = adjoint V ∘L dampedRaise n := by
    ext z : 1
    exact commute_equiv _ (referenceAction n U) (fun u => DFunLike.congr_fun hh u) z
  exact DFunLike.congr_fun (polarShift_intertwines _ (dampedRaise_injective n hn) V V hh he) x
