-- Prove2me | solution 1 for MindUploadingTheory.task_sensor_exact_gain
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:18:30.591106+00:00
-- url     : https://prove2.me/submissions/4e527366-d937-4fc9-8daa-32f17d4ed294

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

open MindUploadingTheory

theorem solution (n k : ℕ)
    (C : Fin n → Fin n → ℝ) (K : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (noise : ℝ)
    (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x, 0 ≤ covQuadratic C x) (hnoise : 0 < noise) :
    taskCovarianceRisk C K - taskCovarianceRisk (sensorCovariance C c noise) K =
      (∑ a, (∑ i, K a i * covAction C c i)^2) / (noise + covQuadratic C c) := by
  unfold taskCovarianceRisk
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp only [covQuadratic, sensorCovariance, ← Finset.sum_sub_distrib, pow_two,
    Finset.sum_mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
