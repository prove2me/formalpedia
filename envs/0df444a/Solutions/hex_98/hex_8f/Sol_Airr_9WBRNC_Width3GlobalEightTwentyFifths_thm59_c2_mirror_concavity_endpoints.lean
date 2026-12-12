-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm59_c2_mirror_concavity_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:50:11.308971+00:00
-- url     : https://prove2.me/submissions/f1293fd6-6b00-42cb-a8be-3494c52314f4

import Mathlib

theorem solution
    (A M c c_lo c_hi R : Int)
    (hc1 : c_lo ≤ c) (hc2 : c ≤ c_hi)
    (hf : (5 * A + 8 * c) * (M - c) ≤ R) :
    (5 * A + 8 * c_lo) * (M - c_lo) ≤ R ∨ (5 * A + 8 * c_hi) * (M - c_hi) ≤ R := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  rw [not_le] at h1 h2
  rcases eq_or_lt_of_le hc1 with e1 | e1
  · subst e1; linarith
  rcases eq_or_lt_of_le hc2 with e2 | e2
  · subst e2; linarith
  have a1 : 0 < c_hi - c := sub_pos.2 e2
  have a2 : 0 < c - c_lo := sub_pos.2 e1
  have a3 : 0 < c_hi - c_lo := by linarith
  nlinarith [mul_pos a1 (sub_pos.2 h1), mul_pos a2 (sub_pos.2 h2), mul_pos a3 (sub_pos.2 (lt_of_lt_of_le (sub_pos.2 h1) le_rfl) |>.trans_le le_rfl |> fun _ => a3), mul_pos (mul_pos a1 a2) a3, mul_nonneg a3.le (sub_nonneg.2 hf)]
