-- Prove2me | solution 1 for CVQKD.Discrete.split_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:11.970082+00:00
-- url     : https://prove2.me/submissions/b138b950-22ab-4592-aef6-437848d3bbe2

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

omit [CompleteSpace H] in
private theorem sum_mass (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) (z : H) :
    ∑ j, mass (W j z) = mass z := by
  simp only [mass,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),hw]
end CVQKD.Discrete
end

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
omit [CompleteSpace H]

theorem solution (d : I → H) (W : J → H →L[ℂ] H)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    ∑ j, (∑' i, mass (W j (d i))) = ∑' i, mass (d i) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _),ENNReal.tsum_comm]
  exact tsum_congr fun _ => by rw [tsum_fintype,sum_mass W hw]
