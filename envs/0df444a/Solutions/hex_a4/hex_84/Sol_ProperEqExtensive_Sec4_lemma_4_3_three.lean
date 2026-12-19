-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_3_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:47:21.424925+00:00
-- url     : https://prove2.me/submissions/554caf1f-5ff9-421a-8e89-c2db5462044c

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_three' (N : ℕ) (hN : 1 ≤ N) (x l εh uσ us : ℝ) (hx : 0 < x)
    (h1 : x / N ≤ l) (hεh : εh < 1 / (N : ℝ) ^ 2)
    (h2 : us < uσ → l ≤ εh * x) (hle : us ≤ uσ) : us = uσ := by
  by_contra hne
  have hlt : us < uσ := lt_of_le_of_ne hle hne
  have h3 := h2 hlt
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  -- εh * x < x / N² ≤ x / N ≤ l
  have h4 : εh * x < 1 / (N : ℝ) ^ 2 * x := mul_lt_mul_of_pos_right hεh hx
  have h5 : 1 / (N : ℝ) ^ 2 * x ≤ x / N := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hNpos]
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hNN hx.le]
  linarith

end ProperEqExtensive.Sec4

theorem solution (N : ℕ) (hN : 1 ≤ N) (x l εh uσ us : ℝ) (hx : 0 < x)
    (h1 : x / N ≤ l) (hεh : εh < 1 / (N : ℝ) ^ 2)
    (h2 : us < uσ → l ≤ εh * x) (hle : us ≤ uσ) : us = uσ :=
  ProperEqExtensive.Sec4.lemma_4_3_three' N hN x l εh uσ us hx h1 hεh h2 hle
