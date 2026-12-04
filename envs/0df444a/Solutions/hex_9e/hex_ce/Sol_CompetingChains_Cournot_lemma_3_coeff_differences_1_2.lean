-- Prove2me | solution 1 for CompetingChains.Cournot.lemma_3_coeff_differences_1_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:14:37.401133+00:00
-- url     : https://prove2.me/submissions/e005200f-5e1c-482d-963f-758b52899e37

import Mathlib
import Definitions.hex_ff.hex_85.Def_CompetingChains_Cournot_Setting

open CompetingChains.Cournot

theorem solution (k γ t σsq : ℝ) (hk : 1 / 3 < k) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ht : 0 < t) (hσ : 0 < σsq) :
    (C k γ t σsq .S .S - C k γ t σsq .N .S =
        t * σsq * (t * σsq + 1) ^ 2 * (4 * k - 1) * (1 - 2 * k) /
          (((4 * (t * σsq) + 4 + γ * (t * σsq)) * k - (t * σsq + 1)) *
            ((8 * (t * σsq + 1) ^ 2 - γ ^ 2 * (t * σsq) ^ 2) * k - 2 * (t * σsq + 1) ^ 2)) ∧
      (0 < C k γ t σsq .S .S - C k γ t σsq .N .S ↔ k < 1 / 2)) ∧
    (C k γ t σsq .S .N - C k γ t σsq .N .N =
        2 * (t * σsq) * (t * σsq + 1) ^ 2 * (1 - 2 * k) /
          ((2 * (t * σsq) + t * σsq * γ + 2) *
            ((8 * (1 + t * σsq) ^ 2 - γ ^ 2 * (t * σsq) ^ 2) * k - 2 * (t * σsq + 1) ^ 2)) ∧
      (0 < C k γ t σsq .S .N - C k γ t σsq .N .N ↔ k < 1 / 2)) := by
  have hx : 0 < t * σsq := mul_pos ht hσ
  simp only [C]
  generalize t * σsq = x at *
  have hg2 : γ ^ 2 < 1 := by nlinarith
  have hSS : 0 < (4 * x + 4 + γ * x) * k - (x + 1) := by nlinarith [mul_nonneg hγ0 hx.le]
  have hSN : 0 < (8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2 := by
    have h1 : 0 < 8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_lt_mul_of_pos_left hk h1, mul_le_mul_of_nonneg_left hg2.le (sq_nonneg x)]
  have hSN' : 0 < (8 * (x + 1) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2 := by
    nlinarith
  have hNN : 0 < 2 * (x + 1) + γ * x := by nlinarith [mul_nonneg hγ0 hx.le]
  have hNN' : 0 < 2 * x + x * γ + 2 := by nlinarith
  have hP : 0 < x * (x + 1) ^ 2 * (4 * k - 1) := by
    have : 0 < 4 * k - 1 := by linarith
    positivity
  have hQ : 0 < 2 * x * (x + 1) ^ 2 := by positivity
  have e1 : k * x / ((4 * x + 4 + γ * x) * k - (x + 1)) -
      ((4 + 4 * x - γ * x) * k - (x + 1)) * x /
        ((8 * (x + 1) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2) =
      x * (x + 1) ^ 2 * (4 * k - 1) * (1 - 2 * k) /
        (((4 * x + 4 + γ * x) * k - (x + 1)) *
          ((8 * (x + 1) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2)) := by
    rw [div_sub_div _ _ hSS.ne' hSN'.ne']
    congr 1; ring
  have e2 : (2 + (2 - γ) * x) * k * x /
        ((8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2) -
      x / (2 * (x + 1) + γ * x) =
      2 * x * (x + 1) ^ 2 * (1 - 2 * k) /
        ((2 * x + x * γ + 2) *
          ((8 * (1 + x) ^ 2 - γ ^ 2 * x ^ 2) * k - 2 * (x + 1) ^ 2)) := by
    rw [div_sub_div _ _ hSN.ne' hNN.ne', div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine ⟨⟨e1, ?_⟩, ⟨e2, ?_⟩⟩
  · rw [e1, div_pos_iff_of_pos_right (mul_pos hSS hSN'), mul_pos_iff_of_pos_left hP]
    constructor <;> intro h <;> linarith
  · rw [e2, div_pos_iff_of_pos_right (mul_pos hNN' hSN), mul_pos_iff_of_pos_left hQ]
    constructor <;> intro h <;> linarith
