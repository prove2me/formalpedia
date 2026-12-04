-- Prove2me | solution 1 for CrossLicensing.ExAnte.boundary_preference
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:43:23.613691+00:00
-- url     : https://prove2.me/submissions/126ce11f-d863-43b8-b595-2349477b5f09

import Definitions.hex_0e.hex_18.Def_CrossLicensing_ExAnte_Model

open CrossLicensing.ExAnte in
theorem solution (k1 β : ℝ)
    (hk1 : (49 : ℝ) / 144 < k1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hregion : (49 : ℝ) / 144 < khat2 k1 β) :
    piBoundary 0 k1 ≤ piBoundary β k1 := by
  unfold khat2 at hregion
  unfold piBoundary boundaryDenom
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  set s := Real.sqrt 3 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hslo : 1.732 < s := by nlinarith
  have hshi : s < 1.7321 := by nlinarith
  set P := (β - 1) * (5 * β - 7) with hPdef
  have hP0 : 0 ≤ P := by nlinarith
  have hden : (4 * s - 7) * P + 48 * (3 - 2 * s) * k1 < 0 := by nlinarith
  have hreg : (49 : ℝ) / 144 < -((4 * s - 5) * P * k1) / ((4 * s - 7) * P + 48 * (3 - 2 * s) * k1) := by
    convert hregion using 2 <;> rw [hPdef] <;> ring
  rw [lt_div_iff_of_neg hden] at hreg
  have hβ25 : β < 2 / 5 := by
    by_contra h
    push_neg at h
    have hP3 : P ≤ 3 := by nlinarith
    have h1 : 0 ≤ (3 - P) * ((4 * s - 5) * k1) := by
      apply mul_nonneg <;> nlinarith
    have h2 : (4 * s - 7) * P ≤ 0 := by nlinarith
    nlinarith
  have hD0 : 0 < (4 * s - 7) * (0 - 1) * (0 + 1) * (5 * 0 - 7) - 48 * (s * 0 + s - 3) * k1 := by
    nlinarith
  have hDb : 0 < (4 * s - 7) * (β - 1) * (β + 1) * (5 * β - 7) - 48 * (s * β + s - 3) * k1 := by
    have : (4 * s - 7) * (β - 1) * (β + 1) * (5 * β - 7) = (4 * s - 7) * P * (β + 1) := by
      rw [hPdef]; ring
    rw [this]
    have h1 : (4 * s - 7) * P * (β + 1) ≥ (4 * s - 7) * 7 * 2 := by
      have hP7 : P ≤ 7 := by nlinarith
      have : (7 * 2 - P * (β + 1)) * (7 - 4 * s) ≥ 0 := by
        apply mul_nonneg <;> nlinarith
      nlinarith
    have h2 : 0 < -(s * β + s - 3) * k1 := by
      apply mul_pos <;> nlinarith
    nlinarith
  have hle : (4 * s - 7) * (β - 1) * (β + 1) * (5 * β - 7) - 48 * (s * β + s - 3) * k1 ≤
      (1 - β) * ((4 * s - 7) * (0 - 1) * (0 + 1) * (5 * 0 - 7) - 48 * (s * 0 + s - 3) * k1) := by
    have hid : (1 - β) * ((4 * s - 7) * (0 - 1) * (0 + 1) * (5 * 0 - 7) - 48 * (s * 0 + s - 3) * k1)
        - ((4 * s - 7) * (β - 1) * (β + 1) * (5 * β - 7) - 48 * (s * β + s - 3) * k1)
        = β * (48 * (2 * s - 3) * k1 + (7 - 4 * s) * (1 - β) * (2 - 5 * β)) := by ring
    have : 0 ≤ β * (48 * (2 * s - 3) * k1 + (7 - 4 * s) * (1 - β) * (2 - 5 * β)) := by
      apply mul_nonneg hβ0
      have : 0 ≤ (7 - 4 * s) * (1 - β) * (2 - 5 * β) := by
        apply mul_nonneg; apply mul_nonneg <;> linarith; linarith
      have : 0 ≤ 48 * (2 * s - 3) * k1 := by
        apply mul_nonneg <;> linarith
      linarith
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq := pow_le_pow_left₀ hDb.le hle 2
  have : 864 * (β - 1) ^ 2 * k1 ^ 2 *
      ((4 * s - 7) * (0 - 1) * (0 + 1) * (5 * 0 - 7) - 48 * (s * 0 + s - 3) * k1) ^ 2 =
      864 * k1 ^ 2 * ((1 - β) * ((4 * s - 7) * (0 - 1) * (0 + 1) * (5 * 0 - 7) - 48 * (s * 0 + s - 3) * k1)) ^ 2 := by ring
  rw [this]
  have : 864 * (0 - 1 : ℝ) ^ 2 * k1 ^ 2 = 864 * k1 ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)
