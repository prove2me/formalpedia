-- Prove2me | solution 1 for AlmostLinearModComp.Composition.U.cost_shape
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:18:14.335027+00:00
-- url     : https://prove2.me/submissions/31034f06-d5d6-424a-ad56-83e0f5596bca

import Mathlib

namespace CostShapeAux

theorem le_two_rpow_two_mul (s : ℝ) (hs : 0 ≤ s) : s ≤ (2:ℝ) ^ (2 * s) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h2 := Real.log_two_gt_d9
  have h1 := Real.add_one_le_exp s
  have : Real.exp s ≤ Real.exp (Real.log 2 * (2 * s)) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

theorem polylog_factor (L : ℝ) (hL : 1 ≤ L) :
    Real.sqrt (L + 3) * (L + 3) ^ 5 * (Real.log (L + 3) / Real.log 2 + 3) ^ 2 ≤
      9 * 4 ^ 8 * (2:ℝ) ^ (32 * Real.sqrt L) := by
  set T := L + 3 with hT
  have hT1 : 1 ≤ T := by linarith
  have hA : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hlog2 := Real.log_two_gt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hlogT : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hD0 : 0 ≤ Real.log T / Real.log 2 + 3 := by positivity
  have hdiv : Real.log T / Real.log 2 ≤ 2 * T := by
    rw [div_le_iff₀ hl2]; nlinarith
  have hD : Real.log T / Real.log 2 + 3 ≤ 3 * T := by linarith
  have hP : Real.sqrt T * T ^ 5 * (Real.log T / Real.log 2 + 3) ^ 2 ≤ T * T ^ 5 * (3 * T) ^ 2 := by
    have h1 : (Real.log T / Real.log 2 + 3) ^ 2 ≤ (3 * T) ^ 2 := pow_le_pow_left₀ hD0 hD 2
    have h2 : Real.sqrt T * T ^ 5 ≤ T * T ^ 5 :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  set s := Real.sqrt L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsL : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hT4 : T ≤ 4 * s ^ 2 := by rw [hsL]; linarith
  have h9 : T * T ^ 5 * (3 * T) ^ 2 = 9 * T ^ 8 := by ring
  have hT8 : T ^ 8 ≤ (4 * s ^ 2) ^ 8 := pow_le_pow_left₀ (by linarith) hT4 8
  have hs16 : s ^ 16 ≤ (2:ℝ) ^ (32 * s) := by
    have h := pow_le_pow_left₀ hs0 (le_two_rpow_two_mul s hs0) 16
    have e : ((2:ℝ) ^ (2 * s)) ^ (16:ℕ) = (2:ℝ) ^ (32 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    linarith
  have e2 : (4 * s ^ 2) ^ 8 = 4 ^ 8 * s ^ 16 := by ring
  calc Real.sqrt T * T ^ 5 * (Real.log T / Real.log 2 + 3) ^ 2 ≤ 9 * T ^ 8 := h9 ▸ hP
    _ ≤ 9 * (4 * s ^ 2) ^ 8 := by linarith
    _ ≤ 9 * 4 ^ 8 * (2:ℝ) ^ (32 * s) := by rw [e2]; nlinarith

/-- C: the repo's explicit log-factor gate bound is of the shape `C₀ n 2^{C₁ √(log₂ n)}`. -/
theorem cost_shape : ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n →
    (85_532_516 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) *
          (Real.log (n : ℝ) / Real.log 2 + 3) ^ 5 *
          (Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3) ^ 2 *
          (2 : ℝ) ^ (2 * Real.sqrt 2 *
            Real.sqrt (Real.log (n : ℝ) / Real.log 2)) ≤
      C₀ * n * Real.rpow 2 (C₁ * Real.sqrt (Real.logb 2 n)) := by
  refine ⟨85_532_516 * (9 * 4 ^ 8), 35, by norm_num, by norm_num, ?_⟩
  intro n hn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log (n : ℝ) / Real.log 2 with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, le_div_iff₀ hl2, one_mul]
    exact Real.log_le_log (by norm_num) hn2
  have hlogb : Real.logb 2 n = L := rfl
  rw [Real.rpow_eq_pow, hlogb]
  set s := Real.sqrt L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hP := polylog_factor L hL
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hE : (2:ℝ) ^ (2 * Real.sqrt 2 * s) ≤ (2:ℝ) ^ (3 * s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hP0 : 0 ≤ Real.sqrt (L + 3) * (L + 3) ^ 5 * (Real.log (L + 3) / Real.log 2 + 3) ^ 2 := by
    have : 0 ≤ Real.log (L + 3) := Real.log_nonneg (by linarith)
    positivity
  calc (85_532_516 : ℝ) * n * Real.sqrt (L + 3) * (L + 3) ^ 5 *
          (Real.log (L + 3) / Real.log 2 + 3) ^ 2 * (2:ℝ) ^ (2 * Real.sqrt 2 * s)
        = (85_532_516 * n) * ((Real.sqrt (L + 3) * (L + 3) ^ 5 *
          (Real.log (L + 3) / Real.log 2 + 3) ^ 2) * (2:ℝ) ^ (2 * Real.sqrt 2 * s)) := by ring
    _ ≤ (85_532_516 * n) * ((9 * 4 ^ 8 * (2:ℝ) ^ (32 * s)) * (2:ℝ) ^ (3 * s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hP hE (by positivity) (by positivity)
    _ = 85_532_516 * (9 * 4 ^ 8) * n * (2:ℝ) ^ (35 * s) := by
        rw [mul_assoc (9 * 4 ^ 8 : ℝ), ← Real.rpow_add (by norm_num)]; ring_nf

end CostShapeAux


theorem solution : ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n →
    (85_532_516 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) *
          (Real.log (n : ℝ) / Real.log 2 + 3) ^ 5 *
          (Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3) ^ 2 *
          (2 : ℝ) ^ (2 * Real.sqrt 2 *
            Real.sqrt (Real.log (n : ℝ) / Real.log 2)) ≤
      C₀ * n * Real.rpow 2 (C₁ * Real.sqrt (Real.logb 2 n)) := CostShapeAux.cost_shape
