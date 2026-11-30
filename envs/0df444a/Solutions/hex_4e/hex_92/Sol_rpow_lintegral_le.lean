-- Prove2me | solution 1 for rpow_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:57.720565+00:00
-- url     : https://prove2.me/submissions/4597f8ef-05e3-4ce0-8702-9de4bced49e7

import Definitions.hex_32.hex_15.Def_SourceProof_b2cd7f386b05b4893b7b8de7
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

theorem solution {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, f x ∂μ) ^ r ≤ (μ Set.univ) ^ (r - 1) * ∫⁻ x, (f x) ^ r ∂μ := by
  first
  | exact Prove2MeSourceProof.h_b2cd7f386b05b4893b7b8de7
  | apply Prove2MeSourceProof.h_b2cd7f386b05b4893b7b8de7 <;> assumption
