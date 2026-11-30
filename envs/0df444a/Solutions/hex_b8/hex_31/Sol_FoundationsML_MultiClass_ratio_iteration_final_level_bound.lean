-- Prove2me | solution 1 for FoundationsML.MultiClass.ratio_iteration_final_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:34:11.816214+00:00
-- url     : https://prove2.me/submissions/cdd326b2-4dfc-4df1-8943-19bf643e2eab

import Mathlib

open Real

theorem solution (C ε : ℝ) (hC1 : 1 < C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    r (⌊Real.logb 2 (Real.logb 2 (1 / ε))⌋₊ + 1) ≤ 2 * C ^ 2 * ε := by
  have hCpos : 0 < C := by linarith
  set q : ℝ := C * Real.sqrt ε with hq
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hq0 : 0 < q := mul_pos hCpos hsε
  -- `√ε ≤ C⁻²`, hence `q ≤ C⁻¹ < 1`
  have hsle : Real.sqrt ε ≤ (C ^ 2)⁻¹ := by
    rw [show (C ^ 2)⁻¹ = Real.sqrt ((C ^ 4)⁻¹) by
      rw [Real.sqrt_inv, show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hεC
  have hqC : q ≤ C⁻¹ := by
    rw [hq]; calc C * Real.sqrt ε ≤ C * (C ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsle hCpos.le
      _ = C⁻¹ := by field_simp
  have hq1 : q < 1 := lt_of_le_of_lt hqC (inv_lt_one_of_one_lt₀ hC1)
  have hε1 : ε < 1 := by
    have : (C ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hC1 (by norm_num))
    linarith
  -- part 1: closed form
  have h1 : ∀ k : ℕ, r k = q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) := by
    intro k
    induction k with
    | zero => rw [hr0]; simp
    | succ k ih =>
      rw [hr k, ih]
      have hs : Real.sqrt (q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) * ε) =
          q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
        congr 2; ring
      rw [hs]
      have he : C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) =
          q ^ (2 * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) := by
        rw [show C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) = q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * q by
          rw [hq]; ring, ← Real.rpow_add_one hq0.ne']
        congr 1; rw [pow_succ]; field_simp; ring
      rw [he]
      apply min_eq_left
      apply Real.rpow_le_one hq0.le hq1.le
      have : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
  set L : ℝ := Real.logb 2 (1 / ε) with hL
  have hL0 : 0 < L := by
    rw [hL]; apply Real.logb_pos (by norm_num); rw [one_div]; exact one_lt_inv₀ hε0 |>.2 hε1
  set m : ℕ := ⌊Real.logb 2 L⌋₊ + 1 with hm
  have h2m : L ≤ (2 : ℝ) ^ m := by
    rcases le_or_gt 0 (Real.logb 2 L) with h | h
    · have hlt : Real.logb 2 L < (m : ℝ) := by rw [hm]; push_cast; exact Nat.lt_floor_add_one _
      have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hL0).1 hlt
      rw [Real.rpow_natCast] at this; exact this.le
    · have hL1 : L < 1 := by
        have := (Real.logb_neg_iff (by norm_num : (1 : ℝ) < 2) hL0).1 h; exact this
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      linarith
  set s : ℝ := ((2 : ℝ) ^ m)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsL : s ≤ 1 / L := by rw [hs, one_div]; exact inv_anti₀ hL0 h2m
  rw [h1 m]
  -- q^(2(1-s)) = C^(2(1-s)) * ε^(1-s)
  have hsplit : q ^ (2 * (1 - s)) = C ^ (2 * (1 - s)) * (ε * ε ^ (-s)) := by
    rw [hq, Real.mul_rpow hCpos.le hsε.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le,
      show (ε : ℝ) * ε ^ (-s) = ε ^ (1 + -s) by rw [Real.rpow_add hε0, Real.rpow_one]]
    congr 2; ring
  rw [hsplit]
  have hC2 : C ^ (2 * (1 - s)) ≤ C ^ 2 := by
    rw [← Real.rpow_natCast C 2]
    exact Real.rpow_le_rpow_of_exponent_le hC1.le (by push_cast; linarith)
  have hεs : ε ^ (-s) ≤ 2 := by
    have h1' : ε ^ (-s) ≤ ε ^ (-(1 / L)) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
    refine h1'.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hε0, hL, Real.logb,
      show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv]]
    have hle : Real.log ε < 0 := Real.log_neg hε0 hε1
    have : Real.log ε * -(1 / (-Real.log ε / Real.log 2)) = Real.log 2 := by
      field_simp
      exact div_self hle.ne
    rw [this, Real.exp_log (by norm_num)]
  calc C ^ (2 * (1 - s)) * (ε * ε ^ (-s)) ≤ C ^ 2 * (ε * 2) := by
        gcongr
    _ = 2 * C ^ 2 * ε := by ring
