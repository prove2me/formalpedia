-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.heavy_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:54.914998+00:00
-- url     : https://prove2.me/submissions/3e520e7c-2192-4c73-9c03-fa4970386b69

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Finset ℤ) (Miss : ℤ → Set Ω) (n : ℝ) (hn : 0 < n)
    (hH : (H.card : ℝ) ≤ n ^ 2)
    (hM : ∀ c ∈ H, μ.real (Miss c) ≤ n ^ (-(3 * Real.log n))) :
    μ.real (⋃ c ∈ H, Miss c) ≤ n ^ (2 - 3 * Real.log n) := by
  have hp : 0 ≤ n ^ (-(3 * Real.log n)) := (Real.rpow_pos_of_pos hn _).le
  calc μ.real (⋃ c ∈ H, Miss c) ≤ ∑ c ∈ H, μ.real (Miss c) := measureReal_biUnion_finset_le H Miss
    _ ≤ ∑ c ∈ H, n ^ (-(3 * Real.log n)) := Finset.sum_le_sum hM
    _ = H.card * n ^ (-(3 * Real.log n)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n ^ 2 * n ^ (-(3 * Real.log n)) := mul_le_mul_of_nonneg_right hH hp
    _ = n ^ (2 - 3 * Real.log n) := by
        rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_two]
