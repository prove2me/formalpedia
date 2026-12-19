-- Prove2me | solution 1 for CVQKD.Discrete.peel_total
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:47.349673+00:00
-- url     : https://prove2.me/submissions/f9082593-4dd6-494a-9273-70ef8b9edbb0

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units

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

variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)

include hs

private theorem peel_energy (a : ℕ) (x : H) :
    ‖peel S a x‖^2 = ‖((adjoint S)^a) x‖^2 - ‖((adjoint S)^(a+1)) x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← matrixUnit_inner S hs,matrixUnit_telescope,inner_sub_right,
    map_sub,← adjoint_inner_left (S^a),← adjoint_inner_left (S^(a+1)),power_adjoint,power_adjoint,
    norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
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
variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)
include hs

theorem solution (K : ℕ) (x : H) :
    (∑ a : Fin K, ‖peel S a x‖^2) = ‖x‖^2 - ‖((adjoint S)^K) x‖^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ‖peel S a x‖^2)]
  simp_rw [peel_energy S hs]
  rw [Finset.sum_range_sub' (fun a => ‖((adjoint S)^a) x‖^2)]
  simp
