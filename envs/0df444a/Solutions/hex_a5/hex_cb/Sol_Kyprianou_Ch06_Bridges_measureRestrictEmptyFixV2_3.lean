-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureRestrictEmptyFixV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:08.122609+00:00
-- url     : https://prove2.me/submissions/7733f32a-0f90-4c95-8893-50647e4e74e8

import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ ∅ = 0 := by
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
