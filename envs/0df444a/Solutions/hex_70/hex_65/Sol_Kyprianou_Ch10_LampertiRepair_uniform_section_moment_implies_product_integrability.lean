-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:50:28.708342+00:00
-- url     : https://prove2.me/submissions/e8c91970-0ed1-4225-ba6f-458adee46736

import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (H : Ω × ξ → ℝ) (hH : Measurable H) (C : ℝ)
    (hSec : ∀ᵐ w ∂P, Integrable (fun z => H (w,z)) Q)
    (hBound : ∀ᵐ w ∂P, ∫ z, ‖H (w,z)‖ ∂Q ≤ C) :
    Integrable H (P.prod Q) := by
  apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
  refine ⟨hSec,?_⟩
  apply Integrable.of_bound hH.aestronglyMeasurable.norm.integral_prod_right' C
  filter_upwards [hBound] with w hw
  have hNon : 0 ≤ ∫ z, ‖H (w,z)‖ ∂Q := integral_nonneg (fun _ => norm_nonneg _)
  change ‖(∫ z, ‖H (w,z)‖ ∂Q)‖ ≤ C
  rwa [Real.norm_eq_abs,abs_of_nonneg hNon]
