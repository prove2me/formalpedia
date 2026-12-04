-- Prove2me | solution 1 for PubFrequency.eq_EC_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:35:10.777161+00:00
-- url     : https://prove2.me/submissions/c4401c33-55bf-4168-b165-c34fe400ccc5

import Mathlib
import Definitions.hex_7d.hex_c8.Def_PubFrequency_PublishingGame

open PubFrequency

lemma pubfreq_key (x s B K : ℝ) (hB0 : B ≠ 0) (hx : 2 - x ≠ 0)
    (hs : s ^ 2 = 6 * K + 1) (hb : 2 * B * (2 - s) = 3 * (2 - x)) :
    (x + 2 * B - 2) ^ 2 / (8 * B ^ 3) - K / B
      = 2 * (6 * K * (s - 3) + s + 1) / (27 * (2 - x)) := by
  rw [div_sub_div _ _ (by positivity) hB0, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination B *
    ((-4 * B ^ 2 * (4 * B + 3 * x - 6)) * hs +
      (48 * B ^ 2 * K - 8 * B ^ 2 * s - 8 * B ^ 2 - 6 * B * s * x + 12 * B * s - 24 * B * x
        + 48 * B - 9 * x ^ 2 + 36 * x - 36) * hb)

theorem solution (α k : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2) (a b : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / α) (hb : 0 ≤ b)
    (h₁ : a = Real.sqrt (2 * k * b / (α * b - 1)))
    (h₂ : b = (Real.sqrt (6 * α * k + 1) + 2) * (2 - α * a) / (2 * α * (1 - 2 * α * k))) :
    pay α k a b = 1 / 6 * (2 * Real.sqrt (6 * α * k + 1) - 3 * α * a + 2) - k / a ∧
    pay α k b a = 2 * (6 * α * k * (Real.sqrt (6 * α * k + 1) - 3) + Real.sqrt (6 * α * k + 1) + 1)
      / (27 * (2 - α * a)) := by
  set s := Real.sqrt (6 * α * k + 1) with hs_def
  have hs2 : s ^ 2 = 6 * (α * k) + 1 := by
    rw [hs_def, Real.sq_sqrt (by positivity)]; ring
  have hs1 : 1 < s := by
    rw [hs_def]
    exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : s < 2 := by nlinarith
  have hx1 : α * a ≤ 1 := by rwa [le_div_iff₀ hα, mul_comm] at ha₁
  have hx0 : 0 ≤ α * a := by positivity
  have hc : 1 - 2 * α * k = (2 - s) * (2 + s) / 3 := by nlinarith
  -- B = α b satisfies 2B(2 − s) = 3(2 − αa)
  have hB : 2 * (α * b) * (2 - s) = 3 * (2 - α * a) := by
    have h2s : (2 - s) ≠ 0 := by linarith
    rw [h₂, hc]; field_simp; ring
  have hBgt : 3 < 2 * (α * b) := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 2 - s)]
  have hb0 : 0 < b := by nlinarith
  have hab : a < b := by
    have : α * a < α * b := by linarith
    exact lt_of_mul_lt_mul_left this hα.le
  have hαb : ¬ α * b ≤ 1 := by linarith
  constructor
  · -- fast firm, (EC.3) second branch
    have hbr : ¬ a ≤ (4 - 2 * α * b) / α := by
      rw [div_eq_mul_inv]
      intro h
      have h' : α * a ≤ 4 - 2 * α * b := by
        calc α * a ≤ α * ((4 - 2 * α * b) * α⁻¹) := by gcongr
          _ = 4 - 2 * α * b := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hx1 (by linarith : (0 : ℝ) ≤ 2 - s)]
    simp only [pay, hab, if_true, fastPay, hαb, if_false, hx1, fastEC3, hbr]
    congr 1
    field_simp
    nlinarith [hB]
  · -- slow firm, (EC.3) second branch
    have hba : ¬ b < a := by linarith
    have hbr : ¬ b ≤ (4 - α * a) / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]
      intro h
      nlinarith [mul_le_mul_of_nonneg_right hx1 (by linarith : (0 : ℝ) ≤ 2 - s),
        mul_le_mul_of_nonneg_left hsl.le hx0]
    simp only [pay, hab, hba, if_false, slowPay, hαb, hx1, if_true, slowEC3, hbr]
    have key := pubfreq_key (α * a) s (α * b) (α * k) (by positivity) (by linarith)
      hs2 hB
    have e1 : (α * a + 2 * α * b - 2) ^ 2 / (8 * α ^ 3 * b ^ 3) - k / b
        = (α * a + 2 * (α * b) - 2) ^ 2 / (8 * (α * b) ^ 3) - α * k / (α * b) := by
      field_simp
    rw [e1, key]; ring
