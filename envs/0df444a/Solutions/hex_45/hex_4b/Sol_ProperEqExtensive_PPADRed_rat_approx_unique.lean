-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.rat_approx_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:06:36.059214+00:00
-- url     : https://prove2.me/submissions/e1fc225c-0d99-4928-8fc1-1f3050b4fd6a

import Mathlib

namespace ProperEqExtensive.PPADRedRRU

theorem rru_main (a b : ℚ) (H : ℕ) (ha : a.den ≤ H) (hb : b.den ≤ H) (r : ℝ)
    (hra : |(a : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) (hrb : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) :
    a = b := by
  by_contra hne
  have hH : (0 : ℝ) < H := by
    have := a.den_pos
    exact_mod_cast lt_of_lt_of_le this ha
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hden : ((a - b).den : ℝ) ≤ (a.den : ℝ) * b.den := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.sub_den_dvd a b)
  have hge : (1 : ℝ) / ((a - b).den : ℝ) ≤ |((a - b : ℚ) : ℝ)| := by
    have hn : 1 ≤ |(a - b).num| := Int.one_le_abs (Rat.num_ne_zero.mpr hsub)
    have hdpos : (0 : ℝ) < (a - b).den := by exact_mod_cast (a - b).den_pos
    rw [div_le_iff₀ hdpos]
    have : ((a - b : ℚ) : ℝ) * (a - b).den = (a - b).num := by
      have h := Rat.mul_den_eq_num (a - b)
      exact_mod_cast h
    rw [← abs_of_pos hdpos, ← abs_mul, this]
    exact_mod_cast hn
  have hdH : (a.den : ℝ) * b.den ≤ (H : ℝ) ^ 2 := by
    have h1 : (a.den : ℝ) ≤ H := by exact_mod_cast ha
    have h2 : (b.den : ℝ) ≤ H := by exact_mod_cast hb
    rw [sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hdpos : (0 : ℝ) < (a - b).den := by exact_mod_cast (a - b).den_pos
  have hlow : 1 / (H : ℝ) ^ 2 ≤ |((a - b : ℚ) : ℝ)| := by
    refine le_trans ?_ hge
    apply one_div_le_one_div_of_le hdpos
    linarith
  have htri : |((a - b : ℚ) : ℝ)| < 1 / (H : ℝ) ^ 2 := by
    have : ((a - b : ℚ) : ℝ) = ((a : ℝ) - r) - ((b : ℝ) - r) := by push_cast; ring
    rw [this]
    calc |((a : ℝ) - r) - ((b : ℝ) - r)| ≤ |(a : ℝ) - r| + |(b : ℝ) - r| := abs_sub _ _
      _ < 1 / (2 * (H : ℝ) ^ 2) + 1 / (2 * (H : ℝ) ^ 2) := add_lt_add hra hrb
      _ = 1 / (H : ℝ) ^ 2 := by field_simp; ring
  linarith

end ProperEqExtensive.PPADRedRRU

open ProperEqExtensive.PPADRedRRU in
theorem solution (a b : ℚ) (H : ℕ) (ha : a.den ≤ H) (hb : b.den ≤ H) (r : ℝ) (hra : |(a : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) (hrb : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) : a = b :=
  rru_main a b H ha hb r hra hrb
