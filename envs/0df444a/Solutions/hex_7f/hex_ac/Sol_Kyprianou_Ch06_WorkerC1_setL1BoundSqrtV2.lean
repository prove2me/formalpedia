-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.setL1BoundSqrtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:30:09.851185+00:00
-- url     : https://prove2.me/submissions/2be0439e-82f5-4086-95dc-d06c36a09597

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {α : Type} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (g : α → ℝ) (C : Real)
    (hCS : (∫ x in E, |g x| ∂μ) ^ 2 ≤ C) :
    ∫ x in E, |g x| ∂μ ≤ Real.sqrt C := by
  have hnn : 0 ≤ ∫ x in E, |g x| ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun x => abs_nonneg (g x)))
  calc ∫ x in E, |g x| ∂μ = Real.sqrt ((∫ x in E, |g x| ∂μ) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt C := Real.sqrt_le_sqrt hCS
