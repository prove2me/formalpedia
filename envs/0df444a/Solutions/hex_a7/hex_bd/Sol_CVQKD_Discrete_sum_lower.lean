-- Prove2me | solution 1 for CVQKD.Discrete.sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:12.840166+00:00
-- url     : https://prove2.me/submissions/27c4776c-3824-4c0e-973b-78ab1673d470

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission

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

theorem solution (p : J → X → ℝ≥0∞) :
    ∑ j, (∫⁻ y, p j y ∂μ) ≤ ∫⁻ y, ∑ j, p j y ∂μ := by
  suffices hh : ∀ s : Finset J, ∑ j ∈ s, (∫⁻ y, p j y ∂μ) ≤ ∫⁻ y, ∑ j ∈ s, p j y ∂μ from
    hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
