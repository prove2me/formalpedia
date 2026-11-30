-- Prove2me | solution 1 for FoundationsML.ModelSelection.prod_measure_ge_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:29:43.616268+00:00
-- url     : https://prove2.me/submissions/8d6d1169-cd07-4665-b5b2-72ea6c711bde

import Mathlib

open MeasureTheory

theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (E : Set (α × β)) (a : ENNReal)
    (h : ∀ x, a ≤ ν (Prod.mk x ⁻¹' E)) :
    a * μ Set.univ ≤ (μ.prod ν) E := by
  rw [← measure_toMeasurable E, Measure.prod_apply (measurableSet_toMeasurable _ _)]
  calc a * μ Set.univ = ∫⁻ _x, a ∂μ := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' toMeasurable (μ.prod ν) E) ∂μ := by
      apply lintegral_mono; intro x
      exact (h x).trans (measure_mono (Set.preimage_mono (subset_toMeasurable _ _)))
