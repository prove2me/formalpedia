-- Prove2me | solution 2 for AvramDividend.Classical.avram_gbB190_nnreal_time_process_measurable_real_time_swapped
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:05.485652+00:00
-- url     : https://prove2.me/submissions/6009b1b5-5546-48f6-8fbd-5616013431ff

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (f : ℝ≥0 → Ω → ℝ)
    (hf : Measurable (fun z : ℝ≥0 × Ω => f z.1 z.2)) :
    Measurable (fun z : Ω × ℝ =>
      f (Real.toNNReal z.2) z.1) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
