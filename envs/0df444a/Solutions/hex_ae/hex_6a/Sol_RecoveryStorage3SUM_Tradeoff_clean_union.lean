-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:09.595735+00:00
-- url     : https://prove2.me/submissions/8839a3f6-b6ed-4ad6-903d-4c6456e39c3c

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Finset ℤ) (E : ℤ → Set Ω) (n δ κ : ℝ) (hn : 1 < n) (hκ : 0 ≤ κ)
    (hC : (C.card : ℝ) ≤ 3 * n ^ (2 - δ))
    (hE : ∀ c' ∈ C, μ.real (E c') ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2)) :
    μ.real (⋃ c' ∈ C, E c') ≤ 3 * κ / Real.log n ^ 2 := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hnd : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos (by linarith) _
  calc μ.real (⋃ c' ∈ C, E c') ≤ ∑ c' ∈ C, μ.real (E c') := measureReal_biUnion_finset_le C E
    _ ≤ ∑ c' ∈ C, κ / (n ^ (2 - δ) * Real.log n ^ 2) := Finset.sum_le_sum hE
    _ = C.card * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * n ^ (2 - δ) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = 3 * κ / Real.log n ^ 2 := by field_simp
