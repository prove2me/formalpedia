-- Prove2me | solution 1 for MetricTSPSublinear.truncation_preserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:58.092051+00:00
-- url     : https://prove2.me/submissions/0c35e943-6c87-4074-ac8a-91230a6cf84b

import Mathlib

theorem solution (μ μhat err Ustar N : ℝ) (hμ0 : 0 ≤ μ) (hμU : μ ≤ Ustar / 2)
    (hlo : μ / 2 - err ≤ μhat) (hhi : μhat ≤ μ) (hN : 0 ≤ N ∧ N ≤ Ustar) :
    let c := min (max μhat 0) (Ustar / 2)
    (μ / 2 - err ≤ c ∧ c ≤ μ) ∧ (0 ≤ c ∧ c ≤ Ustar / 2) ∧ (0 ≤ N + 2 * c ∧ N + 2 * c ≤ 2 * Ustar) := by
  intro c
  have hc0 : 0 ≤ c := le_min (le_max_right _ _) (by linarith)
  have hcU : c ≤ Ustar / 2 := min_le_right _ _
  have hcμ : c ≤ μ := by
    rcases le_total μhat 0 with h | h
    · calc c ≤ max μhat 0 := min_le_left _ _
        _ = 0 := max_eq_right h
        _ ≤ μ := hμ0
    · calc c ≤ max μhat 0 := min_le_left _ _
        _ = μhat := max_eq_left h
        _ ≤ μ := hhi
  have hclo : μ / 2 - err ≤ c := by
    rcases le_total μhat 0 with h | h
    · have : μ / 2 - err ≤ 0 := le_trans hlo h
      linarith
    · have hmax : max μhat 0 = μhat := max_eq_left h
      have hle : μhat ≤ Ustar / 2 := by linarith
      have : c = μhat := by simp only [c, hmax]; exact min_eq_left hle
      rw [this]; exact hlo
  exact ⟨⟨hclo, hcμ⟩, ⟨hc0, hcU⟩, ⟨by linarith [hN.1], by linarith [hN.2]⟩⟩
