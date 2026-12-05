-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.weightedGeometricDensityBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:14.416377+00:00
-- url     : https://prove2.me/submissions/4ee7b77e-a2e7-4ad6-9677-6402af21ca7d

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Filter Set
set_option autoImplicit false

theorem solution (R : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hRz : ∀ x ≤ 0, R x = 0)
    (hFn : ∀ n x, 0 < x → 0 ≤ F n x)
    (hFbd : ∀ n x, 0 < x → F n x ≤ ((n+1 : ℝ)^2 * r^(n+1)) / x)
    (hR : ∀ x > 0, R x = ∑' n, F n x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x * R x| ≤ M := by
  let A (n : ℕ) := (n+1 : ℝ)^2 * r^(n+1)
  have hAn (n : ℕ) : 0 ≤ A n := by unfold A; positivity
  have hA : Summable A := by
    have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr₀] using hr₁
    have h := (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).comp_injective Nat.succ_injective
    simpa only [A, Function.comp_def, Nat.cast_succ] using h
  refine ⟨∑' n, A n, tsum_nonneg hAn, ?_⟩
  intro x
  by_cases hx : 0 < x
  · have hB (n : ℕ) : |x * F n x| ≤ A n := by
      rw [abs_of_nonneg (mul_nonneg hx.le (hFn n x hx)), mul_comm]
      exact (le_div_iff₀ hx).mp (hFbd n x hx)
    have hSum : Summable (fun n => x * F n x) := hA.of_norm_bounded (fun n => by
      simpa only [Real.norm_eq_abs] using hB n)
    rw [hR x hx, ← tsum_mul_left]
    have hpos : 0 ≤ ∑' n, x * F n x := tsum_nonneg fun n => mul_nonneg hx.le (hFn n x hx)
    rw [abs_of_nonneg hpos]
    exact hSum.tsum_le_tsum (fun n => (le_abs_self _).trans (hB n)) hA
  · simp only [hRz x (le_of_not_gt hx), mul_zero, abs_zero]
    exact tsum_nonneg hAn
