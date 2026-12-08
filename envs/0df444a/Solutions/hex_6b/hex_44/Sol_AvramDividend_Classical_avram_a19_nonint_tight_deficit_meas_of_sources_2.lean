-- Prove2me | solution 2 for AvramDividend.Classical.avram_a19_nonint_tight_deficit_meas_of_sources
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:53.090252+00:00
-- url     : https://prove2.me/submissions/d60c98df-71e7-4337-8b2f-bff646b18036

import Mathlib
open Classical MeasureTheory
noncomputable section
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F M B : ℕ → Ω → ℝ) (c : ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hM : ∀ n, AEStronglyMeasurable (M n) P)
    (hB : ∀ n, AEStronglyMeasurable (B n) P) :
    ∀ n, AEStronglyMeasurable
      (fun ω => max (F n ω - (c + (M n ω + B n ω))) 0) P := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
