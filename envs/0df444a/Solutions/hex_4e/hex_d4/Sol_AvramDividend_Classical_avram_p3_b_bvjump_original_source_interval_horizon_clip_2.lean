-- Prove2me | solution 2 for AvramDividend.Classical.avram_p3_b_bvjump_original_source_interval_horizon_clip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:22.165573+00:00
-- url     : https://prove2.me/submissions/a6cba55f-ee98-45e9-88c1-a70a2211fda3

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (s t T : ℝ≥0) :
    (Ioc s t ∩ Iic T) = Ioc s (min t T) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
