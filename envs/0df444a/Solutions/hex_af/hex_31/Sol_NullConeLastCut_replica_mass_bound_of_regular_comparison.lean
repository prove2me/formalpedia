-- Prove2me | solution 1 for NullConeLastCut.replica_mass_bound_of_regular_comparison
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:45:09.455268+00:00
-- url     : https://prove2.me/submissions/8ae240f0-446c-4599-8160-6fb8d4ac8acb

import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

theorem solution
    {Cycle : Type*} [Nonempty Cycle]
    (Z1 Z2 U V : Finset Cycle → ℝ) {K k rho : ℝ}
    (hK : 0 < K) (hk : 0 < k) (hrho : 0 < rho)
    (comparison : ∀ P : Finset Cycle, P.Nonempty →
      0 < Z1 P ∧ Z2 P ≤ Z1 P ∧ Z1 P ≤ K * U P ∧
      k * V P ≤ Z2 P ∧ rho * (U P) ^ 2 ≤ V P) :
    ∀ P : Finset Cycle, P.Nonempty → Z1 P ≤ K ^ 2 / (k * rho) := by
  intro P hP
  obtain ⟨hZ1, hZ2, hZU, hkV, hUV⟩ := comparison P hP
  have hUpos : 0 < U P := by nlinarith
  have h1 : k * (rho * (U P) ^ 2) ≤ Z1 P := by nlinarith
  have h2 : (Z1 P) ^ 2 ≤ K ^ 2 * (U P) ^ 2 := by nlinarith
  have h1' : K ^ 2 * (k * (rho * (U P) ^ 2)) ≤ K ^ 2 * Z1 P := by gcongr
  have h2' : (k * rho) * (Z1 P) ^ 2 ≤ (k * rho) * (K ^ 2 * (U P) ^ 2) := by gcongr
  have h3 : (k * rho) * (Z1 P) ^ 2 ≤ K ^ 2 * Z1 P := by nlinarith
  have h4 : (k * rho) * Z1 P ≤ K ^ 2 := by
    have h3' : ((k * rho) * Z1 P) * Z1 P ≤ K ^ 2 * Z1 P := by nlinarith [h3]
    exact (mul_le_mul_iff_of_pos_right hZ1).mp h3'
  rw [le_div_iff₀ (mul_pos hk hrho)]
  linarith
