-- Prove2me | solution 1 for FourBlockIP.Prop12.midpoint_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:04.512531+00:00
-- url     : https://prove2.me/submissions/e444e4cb-3f24-47c4-9a4b-37377aaaeec2

import Mathlib

theorem solution (T M : ℤ) (hM1 : 1 ≤ M) (hMT : M ≤ T) :
    let h : ℤ → ℤ := fun t => min |2 * T + 1 - t| |t|
    h T = T ∧ h (T - M) = T - M ∧ h (T + M) = T + 1 - M ∧
      h (T - M) + h (T + M) < 2 * h T := by
  intro h
  have e1 : h T = T := by
    simp only [h]
    rw [abs_of_pos (by omega : (0 : ℤ) < 2 * T + 1 - T), abs_of_nonneg (by omega : (0 : ℤ) ≤ T)]
    omega
  have e2 : h (T - M) = T - M := by
    simp only [h]
    rw [abs_of_pos (by omega : (0 : ℤ) < 2 * T + 1 - (T - M)), abs_of_nonneg (by omega : (0 : ℤ) ≤ T - M)]
    omega
  have e3 : h (T + M) = T + 1 - M := by
    simp only [h]
    rw [abs_of_pos (by omega : (0 : ℤ) < 2 * T + 1 - (T + M)), abs_of_pos (by omega : (0 : ℤ) < T + M)]
    omega
  refine ⟨e1, e2, e3, ?_⟩
  rw [e1, e2, e3]; omega
