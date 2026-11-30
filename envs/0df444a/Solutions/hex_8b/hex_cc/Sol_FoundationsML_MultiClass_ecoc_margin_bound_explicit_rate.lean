-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_bound_explicit_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:36.103046+00:00
-- url     : https://prove2.me/submissions/4004761e-9ed8-4e6a-aa39-ac9bd90cc357

import Mathlib

open Real

theorem solution (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d * ℓ ≤ m)
    (θ δ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    16 * Real.sqrt (Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d)) ≤
      70 / Real.sqrt m *
        Real.sqrt (d * Real.log (ℓ * m / d) ^ 2 / θ ^ 2 + Real.log (1 / δ)) := by
  have hℓr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdmr : (d:ℝ) * ℓ ≤ m := by exact_mod_cast hdm
  have hdpos : (0:ℝ) < d := by linarith
  have hℓpos : (0:ℝ) < ℓ := by linarith
  have hmpos : (0:ℝ) < m := by nlinarith
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ2le : θ ^ 2 ≤ 1 := by nlinarith
  have hlog2 : (0.69:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogℓ2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hℓr
  set u : ℝ := Real.log (ℓ * m / d) with hu
  -- ℓ^2 ≤ ℓ m / d
  have hR : (ℓ:ℝ) ^ 2 ≤ ℓ * m / d := by
    rw [le_div_iff₀ hdpos]
    have := mul_le_mul_of_nonneg_left hdmr hℓpos.le
    nlinarith
  have hR0 : (0:ℝ) < ℓ * m / d := by positivity
  have hu2 : 2 * Real.log ℓ ≤ u := by
    have := Real.log_le_log (by positivity) hR
    rw [Real.log_pow] at this; push_cast at this; rw [hu]; linarith
  have hu1 : 1.38 ≤ u := by linarith
  clear_value u
  have hdm1 : (d:ℝ) ≤ m := by nlinarith
  have hm1 : (m:ℝ) ≤ ℓ * m := by nlinarith
  have hm2 : (ℓ:ℝ) * m ≤ ℓ ^ 2 * m := by
    have : (ℓ:ℝ) ≤ ℓ ^ 2 := by nlinarith
    nlinarith
  have hlogℓ0 : 0 < Real.log ℓ := by linarith
  -- bounds on the two logs
  have hL1 : Real.log (2 * Real.exp 1 * ℓ * m / d) ≤ 3 * u := by
    have e : 2 * Real.exp 1 * ℓ * m / d = 2 * (Real.exp 1 * (ℓ * m / d)) := by ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) hR0.ne',
      Real.log_exp, ← hu]
    have : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hL2 : Real.log (Real.exp 1 * ℓ ^ 2 * m / d) ≤ 3 * u := by
    have e : Real.exp 1 * ℓ ^ 2 * m / d = Real.exp 1 * (ℓ * (ℓ * m / d)) := by
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul hℓpos.ne' hR0.ne',
      Real.log_exp, ← hu]
    linarith
  have hB1 : 0 ≤ Real.log (2 * Real.exp 1 * ℓ * m / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hdpos]
    have he : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ); linarith
    have h1 : (d:ℝ) ≤ ℓ * m := by linarith
    have h2 : (0:ℝ) ≤ ℓ * m := by positivity
    nlinarith
  have hB2 : 0 ≤ Real.log (Real.exp 1 * ℓ ^ 2 * m / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hdpos]
    have he : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ); linarith
    have h1 : (d:ℝ) ≤ ℓ ^ 2 * m := by linarith
    have h2 : (0:ℝ) ≤ ℓ ^ 2 * m := by positivity
    nlinarith
  -- q2 bound
  have hq2 : 2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
      Real.log (Real.exp 1 * ℓ ^ 2 * m / d) ≤ 18 * (d * u ^ 2 / θ ^ 2) / m := by
    have hc : 0 ≤ 2 * d / (m * θ ^ 2) := by positivity
    have h1 := mul_le_mul hL1 hL2 hB2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    have e : 18 * (d * u ^ 2 / θ ^ 2) / m = 2 * d / (m * θ ^ 2) * (3 * u * (3 * u)) := by
      field_simp; ring
    rw [e, mul_assoc]; exact h2
  -- q1 bound
  have hA : 0 < 16 * Real.log ℓ / θ ^ 2 := by positivity
  have hq1 : Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) ≤
      (6 * (d * u ^ 2 / θ ^ 2) + Real.log (1 / δ)) / (8 * m) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e : 16 * Real.log ℓ / (δ * θ ^ 2) = (16 * Real.log ℓ / θ ^ 2) * (1 / δ) := by
      field_simp
    rw [e, Real.log_mul hA.ne' (by positivity)]
    have h1 : Real.log (16 * Real.log ℓ / θ ^ 2) ≤ 16 * Real.log ℓ / θ ^ 2 := by
      have := Real.log_le_sub_one_of_pos hA; linarith only [this]
    have h2 : 16 * Real.log ℓ / θ ^ 2 ≤ 6 * (d * u ^ 2 / θ ^ 2) := by
      rw [div_le_iff₀ hθ2]
      have : 6 * (d * u ^ 2 / θ ^ 2) * θ ^ 2 = 6 * d * u ^ 2 := by field_simp
      rw [this]
      have h3' := mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ 6 * u by linarith only [hu1])
        (show (0:ℝ) ≤ u by linarith only [hu1])
      have h3 : 8 * u ≤ 6 * u ^ 2 := by linarith only [h3']
      have h4' := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 6 * d by linarith only [hdr])
        (sq_nonneg u)
      linarith only [h3, h4', hu2]
    linarith only [h1, h2]
  -- combine
  set Q : ℝ := d * u ^ 2 / θ ^ 2 + Real.log (1 / δ) with hQ
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hsum : Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d) ≤ 19 * Q / m := by
    have hdu : 0 ≤ d * u ^ 2 / θ ^ 2 := by positivity
    have e1 : (6 * (d * u ^ 2 / θ ^ 2) + Real.log (1 / δ)) / (8 * m) + 18 * (d * u ^ 2 / θ ^ 2) / m
        = ((6 / 8 + 18) * (d * u ^ 2 / θ ^ 2) + Real.log (1 / δ) / 8) / m := by
      field_simp; ring
    have e2 : 19 * Q / m = (19 * (d * u ^ 2 / θ ^ 2) + 19 * Real.log (1 / δ)) / m := by
      rw [hQ]; ring
    have h3 : ((6 / 8 + 18) * (d * u ^ 2 / θ ^ 2) + Real.log (1 / δ) / 8) / m ≤
        (19 * (d * u ^ 2 / θ ^ 2) + 19 * Real.log (1 / δ)) / m := by
      apply div_le_div_of_nonneg_right _ hmpos.le
      linarith
    linarith
  calc 16 * Real.sqrt (Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d))
      ≤ 16 * Real.sqrt (19 * Q / m) := by gcongr
    _ = 16 * Real.sqrt 19 * (Real.sqrt Q / Real.sqrt m) := by
        rw [mul_div_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_div' _ hmpos.le]; ring
    _ ≤ 70 * (Real.sqrt Q / Real.sqrt m) := by
        have h19 : Real.sqrt 19 ≤ 4.375 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have : 0 ≤ Real.sqrt Q / Real.sqrt m := by positivity
        nlinarith
    _ = 70 / Real.sqrt m * Real.sqrt Q := by ring
