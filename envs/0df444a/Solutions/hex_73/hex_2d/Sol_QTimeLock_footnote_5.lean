-- Prove2me | solution 1 for QTimeLock.footnote_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:36.419184+00:00
-- url     : https://prove2.me/submissions/ee42587a-32f9-4365-834a-8673f919f09a

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

namespace QTimeLock

/-- The general case `T ≥ 5`, via `sin θ ≤ θ`. -/
theorem footnote_5_large (T : ℕ) (hT : 5 ≤ T) :
    (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := by
  have hL2 : 2 ≤ Nat.log 2 (T + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num); omega
  have hPle : 2 ^ Nat.log 2 (T + 1) ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
  set L := Nat.log 2 (T + 1) with hL
  set P : ℝ := (2 : ℝ) ^ L with hP
  have hPpos : 0 < P := by positivity
  -- `P * π ≤ 2 * (4 g + 2)`
  have hkey : P * 3.15 ≤ 2 * (4 * (gOf T : ℝ) + 2) := by
    rcases Nat.even_or_odd' T with ⟨j, rfl | rfl⟩
    · -- even: `2^L ≤ T` since `T + 1` is odd
      have hPT : 2 ^ L ≤ 2 * j := by
        have hdvd : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
        omega
      have hg : gOf (2 * j) = j - 1 := by unfold gOf; omega
      have hj : 3 ≤ j := by omega
      have hPT' : P ≤ 2 * (j : ℝ) := by rw [hP]; exact_mod_cast hPT
      have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
      rw [hg, Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    · have hg : gOf (2 * j + 1) = j := by unfold gOf; omega
      have hj : 2 ≤ j := by omega
      have hPT' : P ≤ 2 * (j : ℝ) + 2 := by
        rw [hP]; have : 2 ^ L ≤ 2 * j + 2 := by omega
        exact_mod_cast this
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
      rw [hg]
      nlinarith
  have hD : 0 < 4 * (gOf T : ℝ) + 2 := by positivity
  have hθ0 : 0 ≤ thetaOf T := by unfold thetaOf; positivity
  have hθπ : thetaOf T ≤ Real.pi := by
    unfold thetaOf
    rw [div_le_iff₀ hD]
    have : (0 : ℝ) ≤ gOf T := Nat.cast_nonneg _
    nlinarith [Real.pi_pos]
  have hs0 : 0 ≤ Real.sin (thetaOf T) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hsθ : Real.sin (thetaOf T) ≤ thetaOf T := Real.sin_le hθ0
  have hPθ : P * thetaOf T ≤ 2 := by
    unfold thetaOf
    rw [← mul_div_assoc, div_le_iff₀ hD]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hk : (2 : ℝ) ^ kOf T * 4 = P ^ 2 := by
    have : kOf T + 2 = L * 2 := by unfold kOf; omega
    rw [hP, ← pow_mul, ← this, pow_add]; norm_num
  have hPs : P * Real.sin (thetaOf T) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hsθ hPpos.le).trans hPθ
  have hPs0 : 0 ≤ P * Real.sin (thetaOf T) := mul_nonneg hPpos.le hs0
  nlinarith

end QTimeLock

open QTimeLock in
theorem solution (T : ℕ) : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := by
  rcases Nat.lt_or_ge T 5 with h | h
  · have hlog1 : Nat.log 2 2 = 1 := by rw [Nat.log_eq_iff] <;> norm_num
    have hlog2 : Nat.log 2 3 = 1 := by rw [Nat.log_eq_iff] <;> norm_num
    have hlog3 : Nat.log 2 4 = 2 := by rw [Nat.log_eq_iff] <;> norm_num
    have hlog4 : Nat.log 2 5 = 2 := by rw [Nat.log_eq_iff] <;> norm_num
    have h6 : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
    interval_cases T
    · simpa [kOf] using Real.sin_sq_le_one _
    · simpa [kOf, hlog1] using Real.sin_sq_le_one _
    · simpa [kOf, hlog2] using Real.sin_sq_le_one _
    · have hg : gOf 3 = 1 := by decide
      simp only [kOf, thetaOf, hg, hlog3, h6, Real.sin_pi_div_six]; norm_num
    · have hg : gOf 4 = 1 := by decide
      simp only [kOf, thetaOf, hg, hlog4, h6, Real.sin_pi_div_six]; norm_num
  · exact footnote_5_large T h
