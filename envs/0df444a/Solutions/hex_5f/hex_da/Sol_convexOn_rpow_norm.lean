-- Prove2me | solution 1 for convexOn_rpow_norm
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:56:09.735666+00:00
-- url     : https://prove2.me/submissions/e7f47b8d-cf1b-4301-a320-8488c14a06ae

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem solution {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc ‖a • x + b • y‖ ^ p ≤ (a * ‖x‖ + b * ‖y‖) ^ p := by
        exact Real.rpow_le_rpow (norm_nonneg _) htri (le_trans zero_le_one hp)
    _ ≤ a * ‖x‖ ^ p + b * ‖y‖ ^ p := by
        have h := (convexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
        simpa using h
