-- Prove2me | solution 1 for MetricTSPSublinear.subquadratic_time_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:14:52.292381+00:00
-- url     : https://prove2.me/submissions/5401a2a8-2339-4359-a937-01ae271babdf

import Mathlib

theorem solution (n a a₀ c T₁ T₂ T₃ T₄ T₅ : ℝ) (hn : 1 ≤ n) (ha : 0 < a) (haa : a ≤ a₀) (ha₀ : a₀ ≤ 1)
    (hca : c * a₀ ≤ 1 / 2)
    (h₁ : T₁ ≤ n ^ (2 - a₀)) (h₂ : T₂ ≤ n ^ (2 - a / 10)) (h₃ : T₃ ≤ n * (n ^ a₀) ^ c)
    (h₄ : T₄ ≤ (n ^ (1 - a)) ^ 2) (h₅ : T₅ ≤ (n ^ (1 - a / 10)) ^ 2) :
    T₁ + T₂ + T₃ + T₄ + T₅ ≤ 5 * n ^ (2 - a / 10) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have mono : ∀ s t : ℝ, s ≤ t → n ^ s ≤ n ^ t := fun s t h => Real.rpow_le_rpow_of_exponent_le hn h
  have sq_eq : ∀ s : ℝ, (n ^ s) ^ 2 = n ^ (2 * s) := by
    intro s; rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num; ring_nf
  have e₁ : n ^ (2 - a₀) ≤ n ^ (2 - a / 10) := mono _ _ (by linarith)
  have e₃ : n * (n ^ a₀) ^ c ≤ n ^ (2 - a / 10) := by
    rw [← Real.rpow_mul hn0.le]
    calc n * n ^ (a₀ * c) = n ^ (1 + a₀ * c) := by rw [Real.rpow_add hn0, Real.rpow_one]
      _ ≤ n ^ (2 - a / 10) := mono _ _ (by nlinarith)
  have e₄ : (n ^ (1 - a)) ^ 2 ≤ n ^ (2 - a / 10) := by
    rw [sq_eq]; exact mono _ _ (by linarith)
  have e₅ : (n ^ (1 - a / 10)) ^ 2 ≤ n ^ (2 - a / 10) := by
    rw [sq_eq]; exact mono _ _ (by linarith)
  linarith
