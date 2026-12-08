-- Prove2me | solution 3 for AvramDividend.Classical.avram_bv_env3_withTop_preorder_vs_ennreal_strict_clock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:01.314422+00:00
-- url     : https://prove2.me/submissions/34056468-ed12-41da-bed6-8e66887c3a96

import Mathlib
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (S : ℝ≥0) (τ : ℝ≥0∞) :
    ((WithTop.some S : ℝ≥0∞) < τ) ↔ ((S : ℝ≥0∞) < τ) := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
