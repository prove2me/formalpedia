-- Prove2me | solution 1 for CVQKD.Discrete.unit_total
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:51.131675+00:00
-- url     : https://prove2.me/submissions/bdef6e76-a251-4007-83d8-d73047fb7ad4

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Theorems.hex_4a.hex_b0.Thm_CVQKD_Discrete_peel_total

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

private theorem raised_norm (a : ℕ) (x : H) : ‖(S^a) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← adjoint_inner_right,power_adjoint,unraise_power S hs,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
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

theorem solution (K m : ℕ) (x : H) :
    (∑ a : Fin K, ‖matrixUnit S m a x‖^2) ≤ ‖x‖^2 := by
  simp only [matrixUnit,comp_apply,raised_norm S hs,peel_total S hs]
  exact sub_le_self _ (sq_nonneg _)
