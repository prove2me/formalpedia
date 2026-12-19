-- Prove2me | solution 1 for CVQKD.Discrete.matrix_element_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:49.865748+00:00
-- url     : https://prove2.me/submissions/fca215dc-c4b1-4454-b1f8-2f95e83d2863

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Theorems.hex_4a.hex_b0.Thm_CVQKD_Discrete_peel_total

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
variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)
include hs

theorem solution (K q : ℕ) (x y : H) :
    (∑ i : Fin K × Fin q, ‖inner ℂ y (matrixUnit S i.1 i.2 x)‖^2) ≤ ‖y‖^2 * ‖x‖^2 := by
  have hh (k : ℕ) (z : H) : (∑ i : Fin k, ‖peel S i z‖^2) ≤ ‖z‖^2 := by
    rw [peel_total S hs]; exact sub_le_self _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul (hh K y) (hh q x)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [matrixUnit_inner S hs, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2
