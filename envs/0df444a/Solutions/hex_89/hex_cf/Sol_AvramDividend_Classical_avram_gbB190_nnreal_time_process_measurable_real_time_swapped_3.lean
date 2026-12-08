-- Prove2me | solution 3 for AvramDividend.Classical.avram_gbB190_nnreal_time_process_measurable_real_time_swapped
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:35.33052+00:00
-- url     : https://prove2.me/submissions/7bd18564-69f3-4cf8-8bd6-522bdca4d6d0

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (f : ℝ≥0 → Ω → ℝ)
    (hf : Measurable (fun z : ℝ≥0 × Ω => f z.1 z.2)) :
    Measurable (fun z : Ω × ℝ =>
      f (Real.toNNReal z.2) z.1) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
