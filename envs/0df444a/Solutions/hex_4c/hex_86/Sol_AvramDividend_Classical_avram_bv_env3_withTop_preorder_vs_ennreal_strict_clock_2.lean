-- Prove2me | solution 2 for AvramDividend.Classical.avram_bv_env3_withTop_preorder_vs_ennreal_strict_clock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:52.45141+00:00
-- url     : https://prove2.me/submissions/facc464d-0c7d-4eb5-8458-ec9a3bc6153a

import Mathlib
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (S : ℝ≥0) (τ : ℝ≥0∞) :
    ((WithTop.some S : ℝ≥0∞) < τ) ↔ ((S : ℝ≥0∞) < τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
