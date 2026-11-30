-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.not_isolated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:22:55.379592+00:00
-- url     : https://prove2.me/submissions/20ea39fd-580e-437b-b5e0-9477ed3846d7

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset ℤ) (Same : ℤ → Set Ω) (n δ L : ℝ) (hL0 : 0 < L)
    (hF : (F.card : ℝ) ≤ 2 * n ^ δ * Real.log n ^ 2) (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L)
    (hS : ∀ a' ∈ F, μ.real (Same a') ≤ 2 / L) :
    μ.real (⋃ a' ∈ F, Same a') ≤ 2 / 3 := by
  calc μ.real (⋃ a' ∈ F, Same a') ≤ ∑ a' ∈ F, μ.real (Same a') := measureReal_biUnion_finset_le F Same
    _ ≤ ∑ a' ∈ F, 2 / L := Finset.sum_le_sum hS
    _ = F.card * (2 / L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 / 3 := by
        rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
