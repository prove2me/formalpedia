-- Prove2me | solution 1 for CompetingChains.Cournot.lemma_3_coeff_differences_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:14:38.078703+00:00
-- url     : https://prove2.me/submissions/fcf43b8a-c98e-4a77-9e40-597bb99b2c3c

import Mathlib
import Definitions.hex_ff.hex_85.Def_CompetingChains_Cournot_Setting

open CompetingChains.Cournot

theorem solution (k γ t σsq : ℝ) (hk : 1 / 3 < k) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (ht : 0 < t) (hσ : 0 < σsq) :
    (C k γ t σsq .S .S - C k γ t σsq .S .N =
        k * (t * σsq) ^ 2 * γ * (t * σsq + 1) * (2 * k - 1) /
          (((4 * (t * σsq) + 4 + γ * (t * σsq)) * k - (t * σsq + 1)) *
            ((8 * (1 + t * σsq) ^ 2 - γ ^ 2 * (t * σsq) ^ 2) * k - 2 * (t * σsq + 1) ^ 2)) ∧
      (0 < C k γ t σsq .S .S - C k γ t σsq .S .N ↔ 1 / 2 < k)) ∧
    (C k γ t σsq .N .S - C k γ t σsq .N .N =
        (t * σsq) ^ 2 * γ * (t * σsq + 1) * (2 * k - 1) /
          ((2 * (t * σsq) + t * σsq * γ + 2) *
            ((8 * (1 + t * σsq) ^ 2 - γ ^ 2 * (t * σsq) ^ 2) * k - 2 * (t * σsq + 1) ^ 2)) ∧
      (0 < C k γ t σsq .N .S - C k γ t σsq .N .N ↔ 1 / 2 < k)) := by
  have hx : 0 < t * σsq := mul_pos ht hσ
  simp only [C]
  generalize t * σsq = x at *
  have hg2 : γ ^ 2 < 1 := by nlinarith
  have hSS : 0 < (4 * x + 4 + γ * x) * k - (x + 1) := by nlinarith [mul_pos hγ0 hx]
  have hSN : 0 < (8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2 := by
    have h1 : 0 < 8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_lt_mul_of_pos_left hk h1, mul_le_mul_of_nonneg_left hg2.le (sq_nonneg x)]
  have hNN : 0 < 2 * (x + 1) + γ * x := by nlinarith [mul_pos hγ0 hx]
  have hNN' : 0 < 2 * x + x * γ + 2 := by nlinarith
  have hk0 : 0 < k := by linarith
  have hP : 0 < k * x ^ 2 * γ * (x + 1) := by positivity
  have hQ : 0 < x ^ 2 * γ * (x + 1) := by positivity
  have e1 : k * x / ((4 * x + 4 + γ * x) * k - (x + 1)) -
      (2 + (2 - γ) * x) * k * x /
        ((8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2) =
      k * x ^ 2 * γ * (x + 1) * (2 * k - 1) /
        (((4 * x + 4 + γ * x) * k - (x + 1)) *
          ((8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2)) := by
    rw [div_sub_div _ _ hSS.ne' hSN.ne']
    congr 1; ring
  have e2 : ((4 + 4 * x - γ * x) * k - (x + 1)) * x /
        ((8 * (x + 1) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2) -
      x / (2 * (x + 1) + γ * x) =
      x ^ 2 * γ * (x + 1) * (2 * k - 1) /
        ((2 * x + x * γ + 2) *
          ((8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2)) := by
    have hSN' : 0 < (8 * (x + 1) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2 := by nlinarith
    rw [div_sub_div _ _ hSN'.ne' hNN.ne', div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine ⟨⟨e1, ?_⟩, ⟨e2, ?_⟩⟩
  · rw [e1, div_pos_iff_of_pos_right (mul_pos hSS hSN), mul_pos_iff_of_pos_left hP]
    constructor <;> intro h <;> linarith
  · rw [e2, div_pos_iff_of_pos_right (mul_pos hNN' hSN), mul_pos_iff_of_pos_left hQ]
    constructor <;> intro h <;> linarith
