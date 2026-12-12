-- Prove2me | solution 1 for MindUploadingTheory.task_sensor_optimal_linear_estimator
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T20:03:51.800125+00:00
-- url     : https://prove2.me/submissions/edaaca8e-43a8-4d1a-bf50-2ba0238198bc

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

open MindUploadingTheory

theorem solution (n k : ℕ)
    (C : Fin n → Fin n → ℝ) (K : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (noise : ℝ)
    (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x, 0 ≤ covQuadratic C x) (hnoise : 0 < noise) :
    ∀ a : Fin k → ℝ,
      linearSensorRisk C K c noise a =
        taskCovarianceRisk (sensorCovariance C c noise) K +
          (noise + covQuadratic C c) *
            ∑ r, (a r - (∑ i, K r i * covAction C c i) / (noise + covQuadratic C c))^2
      ∧ (linearSensorRisk C K c noise a = taskCovarianceRisk (sensorCovariance C c noise) K ↔
        ∀ r, a r = (∑ i, K r i * covAction C c i) / (noise + covQuadratic C c)) := by
  let d := noise + covQuadratic C c
  have hd : d ≠ 0 := (add_pos_of_pos_of_nonneg hnoise (hpsd c)).ne'
  let b (x : Fin n → ℝ) := ∑ i, x i * covAction C c i
  have gain (x : Fin n → ℝ) :
      covQuadratic C x - covQuadratic (sensorCovariance C c noise) x = (b x)^2 / d := by
    unfold b d
    simp only [covQuadratic, sensorCovariance, ← Finset.sum_sub_distrib, pow_two,
      Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have expansion (x : Fin n → ℝ) (u : ℝ) :
      covQuadratic C (fun i => x i - u * c i) =
      covQuadratic C x - u * b x - u * b x + u^2 * covQuadratic C c := by
    have cross : (∑ i, ∑ j, c i * C i j * x j) = b x := by
      rw [Finset.sum_comm]
      simp only [b, covAction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hsym j i]
      ring
    conv_rhs => lhs; lhs; rhs; rw [← cross]
    simp only [b, covAction, covQuadratic, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro a
  have identity : linearSensorRisk C K c noise a =
      taskCovarianceRisk (sensorCovariance C c noise) K +
      d * ∑ r, (a r - b (K r) / d)^2 := by
    unfold linearSensorRisk taskCovarianceRisk
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have g : covQuadratic (sensorCovariance C c noise) (K r) =
        covQuadratic C (K r) - b (K r)^2 / d := by
      rw [← gain]
      ring
    rw [expansion, g]
    have hden : covQuadratic C c = d - noise := by unfold d; ring
    rw [hden]
    field_simp
    ring
  refine ⟨identity, ?_⟩
  rw [identity, add_eq_left, mul_eq_zero, or_iff_right hd,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg _)]
  simp [sq_eq_zero_iff, sub_eq_zero, b, d]
