-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_half_known_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:13.307107+00:00
-- url     : https://prove2.me/submissions/f14a231f-6339-4511-a1f3-cec9bca954e7

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma fAlpha_half_eq_of_sq (x₁ x₂ c₁ c₂ : ℝ) (h₁ : 0 < x₁) (h₁' : x₁ < 1) (h₂ : 0 < x₂) (h₂' : x₂ < 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (e₁ : (1 - x₁) / x₁ = c₁ ^ 2) (e₂ : (1 - x₂) / x₂ = c₂ ^ 2) :
    fAlpha (1 / 2) x₁ x₂ = 1 / (1 + c₁ * c₂) := by
  unfold fAlpha
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith), e₁, e₂,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc₁, Real.sqrt_sq hc₂]

theorem binRegret_fAlpha_half_known_ge :
    (0.02289 : ℝ) ≤ binRegret (fAlpha (1 / 2)) 0 1 (361 / 482) 1 1 (75296 / 1252955)
      (87042176 / 93453875) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  have hH := fAlpha_half_eq_of_sq (361 / 482) (1156 / 1181) (11 / 19) (5 / 34)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL := fAlpha_half_eq_of_sq (361 / 482) (49 / 274) (11 / 19) (15 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hH, hL]
  norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (0.02289 : ℝ) ≤ binRegret (fAlpha (1 / 2)) 0 1 (361 / 482) 1 1 (75296 / 1252955)
      (87042176 / 93453875) :=
  binRegret_fAlpha_half_known_ge
