-- Prove2me | solution 2 for QTimeLock.footnote_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:03:41.455339+00:00
-- url     : https://prove2.me/submissions/06eef436-89b3-4792-803e-724561f61ad9

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

open QTimeLock in
theorem solution (T : ℕ) : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := by
  have hL : 2 ^ Nat.log 2 (T + 1) ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
  generalize hLdef : Nat.log 2 (T + 1) = L at hL
  have hk : kOf T = 2 * L - 2 := by unfold kOf; rw [hLdef]
  rcases Nat.lt_or_ge L 2 with hL1 | hL1
  · have : kOf T = 0 := by omega
    rw [this, pow_zero, one_mul]
    exact Real.sin_sq_le_one _
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have hl : 1 ≤ l := by omega
  have hk' : kOf T = 2 * l := by omega
  set h : ℕ := (T + 1) / 2 with hh
  have hP : 2 ^ l ≤ h := by
    rw [pow_succ] at hL
    omega
  have hP2 : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  have hg : (gOf T : ℝ) = (h : ℝ) - 1 := by
    unfold gOf
    rw [Nat.cast_sub (by omega)]
    simp [hh]
  have hPr : (2 : ℝ) ^ l ≤ h := by exact_mod_cast hP
  have hP2r : (2 : ℝ) ≤ 2 ^ l := by exact_mod_cast hP2
  have hθ : thetaOf T = Real.pi / (4 * (h : ℝ) - 2) := by
    unfold thetaOf; rw [hg]; congr 1; ring
  have hden : (0 : ℝ) < 4 * (h : ℝ) - 2 := by linarith
  have hθ0 : 0 ≤ thetaOf T := by rw [hθ]; exact div_nonneg Real.pi_pos.le hden.le
  have hθpi : thetaOf T ≤ Real.pi := by
    rw [hθ, div_le_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hs0 : 0 ≤ Real.sin (thetaOf T) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have key : (2 : ℝ) ^ l * Real.sin (thetaOf T) ≤ 1 := by
    rcases Nat.lt_or_ge h 3 with h3 | h3
    · have h2 : h = 2 := by omega
      have : thetaOf T = Real.pi / 6 := by rw [hθ, h2]; norm_num
      rw [this, Real.sin_pi_div_six]
      have : (2 : ℝ) ^ l ≤ 2 := by rw [h2] at hPr; exact_mod_cast hPr
      linarith
    · have h3r : (3 : ℝ) ≤ h := by exact_mod_cast h3
      have hsin : Real.sin (thetaOf T) ≤ thetaOf T := Real.sin_le hθ0
      have hθ1 : (h : ℝ) * thetaOf T ≤ 1 := by
        rw [hθ, ← mul_div_assoc, div_le_one hden]
        nlinarith [Real.pi_lt_d2, Real.pi_pos]
      calc (2 : ℝ) ^ l * Real.sin (thetaOf T) ≤ (h : ℝ) * thetaOf T :=
            mul_le_mul hPr hsin hs0 (by linarith)
        _ ≤ 1 := hθ1
  rw [hk', pow_mul', ← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) hs0) key
