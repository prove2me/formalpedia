-- Prove2me | solution 1 for Kyprianou.Ch05.pureJumpCompactNullImageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:45:35.766566+00:00
-- url     : https://prove2.me/submissions/e8b542bf-8aed-4aa4-a677-15796f6c3c52

import Mathlib
import Mathlib.MeasureTheory.Measure.Hausdorff
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Compact Lipschitz image cover gives closed range nullity. -/
theorem solution
    (f : ℝ≥0 → ℝ) (T : ℝ≥0)
    (K : Set ℝ) (g : ℝ → ℝ)
    (hc : IsCompact K) (hn : volume K = 0)
    (hg : LipschitzWith 1 g)
    (hs : f '' Icc 0 T ⊆ g '' K) :
    volume (closure (f '' Icc 0 T)) = 0 := by
  have hclosed : IsClosed (g '' K) :=
    (hc.image hg.continuous).isClosed
  have hnull : volume (g '' K) = 0 := by
    have h := hg.hausdorffMeasure_image_le (d := 1) (by norm_num) K
    rw [MeasureTheory.hausdorffMeasure_real, hn, mul_zero] at h
    exact le_antisymm h bot_le
  exact measure_mono_null (closure_minimal hs hclosed) hnull
