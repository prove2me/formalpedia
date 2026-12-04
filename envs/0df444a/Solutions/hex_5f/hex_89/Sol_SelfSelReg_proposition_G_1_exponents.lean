-- Prove2me | solution 1 for SelfSelReg.proposition_G_1_exponents
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:30:46.387684+00:00
-- url     : https://prove2.me/submissions/bb881bd8-b488-412c-9dbf-7a4741607c86

import Mathlib
import Definitions.hex_b3.hex_c9.Def_SelfSelReg_hypK

open SelfSelReg

theorem solution (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (B Δ ε : ℝ) (hB : 1 ≤ B)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) (K εint : ℝ) (s : ℕ)
    (hKdef : K = hypK B Δ) (hsdef : s = hypS B Δ n) (hεdef : εint = hypEpsInt B Δ ε n) :
    -- (184)
    (Real.log ((n : ℝ) * k / εint) = Real.log ((n : ℝ) * k) + max (Real.log (1 / ε)) (K ^ 6 * s) ∧
      Real.log ((n : ℝ) * k) + max (Real.log (1 / ε)) (K ^ 6 * s) ≤
        (1 + 2 * K ^ 10) * Real.log ((n : ℝ) * k / ε) ∧
      (1 + 2 * K ^ 10) * Real.log ((n : ℝ) * k / ε) ≤ 3 * K ^ 10 * Real.log ((n : ℝ) * k / ε)) ∧
    -- (186)
    ((k : ℝ) * (((n : ℝ) * k) ^ (4 * K ^ 10 + 12 * K ^ 4) + ((n : ℝ) * k / ε) ^ (15 * K ^ 12)) ≤
        2 * ((n : ℝ) * k / ε) ^ (15 * K ^ 12 + 1) ∧
      2 * ((n : ℝ) * k / ε) ^ (15 * K ^ 12 + 1) ≤ 2 * ((n : ℝ) * k / ε) ^ (K ^ 13)) := by
  have hK128 : 128 ≤ K := by
    rw [hKdef, hypK, le_div_iff₀ (by positivity)]
    have h1 : Δ ^ 4 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    have h2 : (2 : ℝ) ^ 3 ≤ (1 + B ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by nlinarith) 3
    linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans hk hkn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) * k := ⟨_, rfl⟩
  rw [← hN]
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hN0 : 0 < N := by linarith
  have hnN : (n : ℝ) ≤ N := by rw [hN]; nlinarith
  have hkN : (k : ℝ) ≤ N := by rw [hN]; nlinarith
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = Real.log N := ⟨_, rfl⟩
  have hL01 : 1 ≤ L0 := by
    rw [hL0, Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogn : Real.log n ≤ L0 := by rw [hL0]; exact Real.log_le_log (by linarith) hnN
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (1 / ε) := ⟨_, rfl⟩
  have hl' : l = -Real.log ε := by rw [hl, one_div, Real.log_inv]
  have hl0 : 0 ≤ l := by rw [hl']; have := Real.log_nonpos hε.le hε1.le; linarith
  have hL : Real.log (N / ε) = L0 + l := by
    rw [Real.log_div hN0.ne' hε.ne', hL0, hl']; ring
  have hs1 : (s : ℝ) ≤ K ^ 4 * Real.log n + 1 := by
    rw [hsdef, hypS, ← hKdef]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hK6s : K ^ 6 * s ≤ 2 * (K ^ 10 * L0) := by
    have h1 : K ^ 6 * s ≤ K ^ 6 * (K ^ 4 * Real.log n + 1) :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    have h2 : K ^ 6 * (K ^ 4 * Real.log n + 1) = K ^ 10 * Real.log n + K ^ 6 := by ring
    have h3 : K ^ 10 * Real.log n ≤ K ^ 10 * L0 := mul_le_mul_of_nonneg_left hlogn (by positivity)
    have h4 : K ^ 6 ≤ K ^ 10 := pow_le_pow_right₀ hK1 (by norm_num)
    have h5 : K ^ 10 * 1 ≤ K ^ 10 * L0 := mul_le_mul_of_nonneg_left hL01 (by positivity)
    linarith
  have hεint : εint = min ε (Real.exp (-(K ^ 6 * s))) := by
    rw [hεdef, hypEpsInt, ← hKdef, ← hsdef]
  have hK10 : 1 ≤ K ^ 10 := one_le_pow₀ hK1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hl]
    rcases le_total ε (Real.exp (-(K ^ 6 * s))) with h | h
    · rw [hεint, min_eq_left h, hL]
      have h1 : Real.log ε ≤ -(K ^ 6 * s) := by
        have := Real.log_le_log hε h
        rwa [Real.log_exp] at this
      rw [max_eq_left (by linarith), hL0]
    · rw [hεint, min_eq_right h, Real.log_div hN0.ne' (Real.exp_pos _).ne', Real.log_exp, ← hL0]
      have h1 : -(K ^ 6 * s) ≤ Real.log ε := by
        have := Real.log_le_log (Real.exp_pos _) h
        rwa [Real.log_exp] at this
      rw [max_eq_right (by linarith)]
      ring
  · rw [← hl, hL, ← hL0]
    have hp : 0 ≤ K ^ 10 * l := by positivity
    have hp2 : 0 ≤ K ^ 10 * L0 := by positivity
    have hm : max l (K ^ 6 * s) ≤ l + 2 * (K ^ 10 * L0) + 2 * (K ^ 10 * l) :=
      max_le (by linarith) (by linarith)
    have e : (1 + 2 * K ^ 10) * (L0 + l) = L0 + (l + 2 * (K ^ 10 * L0) + 2 * (K ^ 10 * l)) := by
      ring
    rw [e]
    linarith
  · rw [hL]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · obtain ⟨x, hx⟩ : ∃ x, x = N / ε := ⟨_, rfl⟩
    rw [← hx]
    have hNx : N ≤ x := by
      rw [hx, le_div_iff₀ hε]
      nlinarith
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have h10 : 4 * K ^ 10 ≤ K ^ 12 := by
      have e : K ^ 12 = K ^ 2 * K ^ 10 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h4 : 12 * K ^ 4 ≤ K ^ 12 := by
      have e : K ^ 12 = K ^ 8 * K ^ 4 := by ring
      rw [e]
      have : K ≤ K ^ 8 := le_self_pow₀ hK1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hK12 : 0 ≤ K ^ 12 := by positivity
    have he : 4 * K ^ 10 + 12 * K ^ 4 ≤ 15 * K ^ 12 := by linarith
    have h1 : N ^ (4 * K ^ 10 + 12 * K ^ 4) ≤ x ^ (15 * K ^ 12) :=
      le_trans (Real.rpow_le_rpow hN0.le hNx (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hx1 he)
    have h2 : x ^ (15 * K ^ 12 + 1) = x ^ (15 * K ^ 12) * x := Real.rpow_add_one hx0.ne' _
    have hxE : 0 ≤ x ^ (15 * K ^ 12) := Real.rpow_nonneg hx0.le _
    rw [h2]
    have h3 : (k : ℝ) * (N ^ (4 * K ^ 10 + 12 * K ^ 4) + x ^ (15 * K ^ 12)) ≤
        x * (2 * x ^ (15 * K ^ 12)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hx0.le
    linarith
  · obtain ⟨x, hx⟩ : ∃ x, x = N / ε := ⟨_, rfl⟩
    rw [← hx]
    have hNx : N ≤ x := by
      rw [hx, le_div_iff₀ hε]
      nlinarith
    have hx1 : 1 ≤ x := by linarith
    have hK12 : 1 ≤ K ^ 12 := one_le_pow₀ hK1
    have he : 15 * K ^ 12 + 1 ≤ K ^ 13 := by
      have e : K ^ 13 = K * K ^ 12 := by ring
      rw [e]
      have : 128 * K ^ 12 ≤ K * K ^ 12 := mul_le_mul_of_nonneg_right hK128 (by positivity)
      linarith
    have := Real.rpow_le_rpow_of_exponent_le hx1 he
    linarith
