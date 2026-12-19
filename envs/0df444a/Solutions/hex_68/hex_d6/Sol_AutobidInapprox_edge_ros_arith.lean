-- Prove2me | solution 1 for AutobidInapprox.edge_ros_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:28:41.777457+00:00
-- url     : https://prove2.me/submissions/9c108ee8-4068-443c-8e85-a604fbc45325

import Mathlib

noncomputable section

theorem solution (ε M x : ℝ) (hε : 0 < ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 * (1 + ε) ≤ M → 1 + x ≤ 1 + ε + x * (1 + ε) / M → x ≤ 2 * ε) ∧
    (1 + ε ≤ M → 1 + ε + x * (1 + ε) / M ≠ (1 + ε) / M + x) := by
  refine ⟨fun hM h => ?_, fun hM h => ?_⟩
  · have hMpos : 0 < M := by linarith
    have hq : x * (1 + ε) / M ≤ x / 2 := by
      rw [div_le_iff₀ hMpos]
      nlinarith
    linarith
  · have hMpos : 0 < M := by linarith
    have hq : (1 + ε) / M ≤ 1 := (div_le_one hMpos).2 hM
    have key : (1 + ε) + x * (1 + ε) / M - ((1 + ε) / M + x) = (1 - x) * (1 - (1 + ε) / M) + ε := by
      field_simp; ring
    have : 0 < (1 - x) * (1 - (1 + ε) / M) + ε := by
      have := mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hq)
      linarith
    linarith
