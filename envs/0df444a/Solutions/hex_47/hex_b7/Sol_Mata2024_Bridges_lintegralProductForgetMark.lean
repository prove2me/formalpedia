-- Prove2me | solution 1 for Mata2024.Bridges.lintegralProductForgetMark
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:35:35.10726+00:00
-- url     : https://prove2.me/submissions/0fe5b894-f03d-433c-9986-0a40059f0722

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [SFinite μ] [SFinite ν] [IsProbabilityMeasure κ]
    (c : ℝ≥0∞) (f : A×B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : A×B×C,f (z.1,z.2.1) ∂(c • μ).prod (ν.prod κ)) =
      c*(∫⁻ z,f z ∂μ.prod ν) := by
  have hg : Measurable fun z : A × B × C => f (z.1, z.2.1) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hf.aemeasurable, lintegral_smul_measure]
  simp only [smul_eq_mul]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [lintegral_prod]
  · simp
  · exact (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
