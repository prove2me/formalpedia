-- Prove2me | solution 1 for ProperEqExtensive.L46.slot_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:46:05.348641+00:00
-- url     : https://prove2.me/submissions/6ba3f0ce-8747-4674-9f52-c03994666ee4

import Mathlib

namespace ProperEqExtensive
namespace SL

theorem sl_main (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh a b X Y : ℝ) (hY : 0 ≤ Y) (hεh : 0 ≤ εh) (ha : a ≤ 2 * X) (hb : Y / (4 * (N : ℝ) ^ 2 * d) ≤ b) (hXY : X ≤ εh * Y) (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d)) : a ≤ ε * b := by
  have hD : (0 : ℝ) < 4 * (N : ℝ) ^ 2 * d := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h8 : (8 : ℝ) * (N : ℝ) ^ 2 * d = 2 * (4 * (N : ℝ) ^ 2 * d) := by ring
  rw [h8] at hεε
  have hε0 : 0 ≤ ε := by
    have := le_trans hεh hεε
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have h1 : a ≤ 2 * (εh * Y) := by linarith
  have h2 : 2 * (εh * Y) ≤ 2 * (ε / (2 * (4 * (N : ℝ) ^ 2 * d)) * Y) := by
    have := mul_le_mul_of_nonneg_right hεε hY; linarith
  have h3 : 2 * (ε / (2 * (4 * (N : ℝ) ^ 2 * d)) * Y) = ε * (Y / (4 * (N : ℝ) ^ 2 * d)) := by
    field_simp
  have h4 : ε * (Y / (4 * (N : ℝ) ^ 2 * d)) ≤ ε * b := mul_le_mul_of_nonneg_left hb hε0
  linarith

end SL
end ProperEqExtensive

theorem solution (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh a b X Y : ℝ) (hY : 0 ≤ Y) (hεh : 0 ≤ εh) (ha : a ≤ 2 * X) (hb : Y / (4 * (N : ℝ) ^ 2 * d) ≤ b) (hXY : X ≤ εh * Y) (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d)) : a ≤ ε * b :=
  ProperEqExtensive.SL.sl_main N d hN hd ε εh a b X Y hY hεh ha hb hXY hεε
