-- Prove2me | solution 1 for FoundationsML.MultiClass.ratio_iteration_bad_event_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:11.396775+00:00
-- url     : https://prove2.me/submissions/b16ee013-0bf2-464d-8cdc-697cd1b00b3e

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

theorem solution : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ ε : ℝ, 2 * Real.log n / n ≤ ε → ε < 1 →
    ∀ N : ℕ, (N : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / ε)) →
      4 * N * Real.exp (-(n * ε / 2)) ≤ ε := by
  refine ⟨⌈Real.exp 64⌉₊, fun n hn ε hε hε1 N hN => ?_⟩
  have hn' : Real.exp 64 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 64) hn'
  set x := Real.log n with hx
  have hx64 : 64 ≤ x := by
    rw [hx, ← Real.log_exp 64]; exact Real.log_le_log (Real.exp_pos _) hn'
  have hxpos : 0 < x := by linarith
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  -- exp bound
  have hexp : Real.exp (-(n * ε / 2)) ≤ 1 / n := by
    have h1 : x ≤ n * ε / 2 := by
      have := (div_le_iff₀ hnpos).1 hε
      linarith
    calc Real.exp (-(n * ε / 2)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / n := by rw [Real.exp_neg, hx, Real.exp_log hnpos, one_div]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp; exact hεpos.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  -- log₂(1/ε) > 1
  have hl2 : 0 < Real.logb 2 (1 / ε) := by
    by_contra h
    push Not at h
    have : Real.logb 2 (Real.logb 2 (1 / ε)) ≤ 0 := by
      rcases h.lt_or_eq with h' | h'
      · rw [Real.logb_nonpos_iff' (by norm_num)] <;> linarith [Real.logb_nonneg (b := 2) (by norm_num)
          (show (1:ℝ) ≤ 1 / ε by rw [le_div_iff₀ hεpos]; linarith)]
      · rw [h']; simp
    linarith
  -- 1/ε ≤ n
  have hinv : 1 / ε ≤ n := by
    rw [div_le_iff₀ hεpos]
    have h2 : 2 * x / n ≤ ε := hε
    rw [div_le_iff₀ hnpos] at h2
    nlinarith
  have hmono1 : Real.logb 2 (1 / ε) ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv
  have hmono2 : Real.logb 2 (Real.logb 2 (1 / ε)) ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le (by norm_num) hl2 hmono1
  -- log₂ log₂ n ≤ x / 2
  have hlog2 : 0.64 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsq : 0.8 ≤ Real.sqrt (Real.log 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hy : 0 < x / Real.log 2 := div_pos hxpos (by linarith)
  have hkey : Real.logb 2 (Real.logb 2 n) ≤ x / 2 := by
    have e : Real.logb 2 n = x / Real.log 2 := rfl
    rw [e, Real.logb]
    have hl := Real.log_le_rpow_div hy.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hl
    have hs : Real.sqrt (x / Real.log 2) = Real.sqrt x / Real.sqrt (Real.log 2) :=
      Real.sqrt_div' x (by linarith)
    rw [hs] at hl
    have hsx : 8 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
    have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    rw [div_le_iff₀ (by linarith)]
    have hsl : 0 < Real.sqrt (Real.log 2) := by linarith
    calc Real.log (x / Real.log 2) ≤ Real.sqrt x / Real.sqrt (Real.log 2) / (1 / 2) := hl
      _ = 2 * Real.sqrt x / Real.sqrt (Real.log 2) := by ring
      _ ≤ x / 2 * Real.log 2 := by
        rw [div_le_iff₀ hsl]
        nlinarith [mul_le_mul hsq hlog2 (by norm_num) (by linarith)]
  have hN2 : 2 * (N : ℝ) ≤ x := by linarith
  calc 4 * (N : ℝ) * Real.exp (-(n * ε / 2)) ≤ 4 * N * (1 / n) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 2 * x / n := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hnpos.le
    _ ≤ ε := hε
