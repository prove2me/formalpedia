-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.normalizedPushforwardSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:23:33.500428+00:00
-- url     : https://prove2.me/submissions/443ff2aa-05a8-45f3-9ace-cc3579ce188e

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Nonnegative support of a normalised pushforward follows from a.e. nonnegativity on the restriction. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ)
    (hf : AEMeasurable f (P.restrict E))
    (hn : ∀ᵐ w ∂P.restrict E, 0 ≤ f w) :
    ((P E)⁻¹ • Measure.map f (P.restrict E)) (Iio 0) = 0 := by
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hf measurableSet_Iio]
  have h : P.restrict E (f ⁻¹' Iio 0) = 0 := by
    have hnull := (ae_iff.mp hn)
    exact measure_mono_null (fun w hw => not_le.mpr hw) hnull
  rw [h, smul_zero]
