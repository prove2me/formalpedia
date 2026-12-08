-- Prove2me | solution 3 for AvramDividend.Classical.avram_p3_b_bvjump_original_source_interval_horizon_clip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:44.056179+00:00
-- url     : https://prove2.me/submissions/7175c111-ef04-4774-a529-c74c921b27c4

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (s t T : ℝ≥0) :
    (Ioc s t ∩ Iic T) = Ioc s (min t T) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
