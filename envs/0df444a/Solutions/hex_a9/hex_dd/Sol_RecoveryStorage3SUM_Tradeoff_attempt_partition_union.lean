-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.attempt_partition_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:53.205969+00:00
-- url     : https://prove2.me/submissions/c9a9c832-15de-426c-b1db-255a12c4c6a9

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ) (Fail : Fin K → Set Ω) (n c : ℝ) (hn : 1 < n)
    (hF : ∀ k, μ.real (Fail k) ≤ 1 / Real.log n ^ 2) (hK : (K : ℝ) ≤ c * Real.log n) :
    μ.real (⋃ k, Fail k) ≤ c / Real.log n := by
  have hlog : 0 < Real.log n := Real.log_pos hn
  calc μ.real (⋃ k, Fail k) ≤ ∑ k, μ.real (Fail k) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin K, 1 / Real.log n ^ 2 := Finset.sum_le_sum (fun k _ => hF k)
    _ = K / Real.log n ^ 2 := by simp [div_eq_mul_inv]
    _ ≤ c * Real.log n / Real.log n ^ 2 := by gcongr
    _ = c / Real.log n := by field_simp
