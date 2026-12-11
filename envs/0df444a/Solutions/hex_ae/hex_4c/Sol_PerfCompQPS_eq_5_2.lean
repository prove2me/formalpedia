-- Prove2me | solution 1 for PerfCompQPS.eq_5_2
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-11T15:57:45.981415+00:00
-- url     : https://prove2.me/submissions/91ab805d-76b8-4569-b442-72f3597cd622

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_15.hex_b1.Def_PerfCompQPS_KMatrix

open PerfCompQPS QMAPerfectCompleteness.Main

theorem solution (h d m : ℕ) (hm1 : 2 ^ (h * d + 2) ≤ m) (hm2 : m < 2 ^ ((h + 1) * d + 1)) :
    2 ^ (Nat.size m - 1) ≤ m ∧ m < 2 ^ Nat.size m ∧
    h * d + 3 ≤ Nat.size m ∧ Nat.size m ≤ (h + 1) * d + 1 ∧
    alphaOf m * betaOf h d m = (2 : ℝ) ^ ((h * d : ℤ) - Nat.size m - 1) ∧
    1 / 4 ≤ alphaOf m ∧ alphaOf m < 1 / 2 ∧ 0 < betaOf h d m ∧ betaOf h d m ≤ 1 / 4 ∧
    alphaOf m + alphaOf m * betaOf h d m = ((m : ℝ) + 2 ^ (h * d)) / 2 ^ (Nat.size m + 1) ∧
    alphaOf m + alphaOf m * betaOf h d m ≤ 2 * alphaOf m ∧ 2 * alphaOf m < 1 := by
  have hk : h * d + 2 < Nat.size m := Nat.lt_size.mpr hm1
  have hpred : Nat.size m - 1 + 1 = Nat.size m := by omega
  have hlo : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.mp (by omega)
  have hhi := Nat.lt_size_self m
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm

  have ha : alphaOf m = (m : ℝ) / 2 ^ (Nat.size m + 1) := by rfl
  have hb : betaOf h d m = (2 : ℝ) ^ (h * d) / m := by rfl
  have hproduct : alphaOf m * betaOf h d m = (2 : ℝ) ^ (h * d) / 2 ^ (Nat.size m + 1) := by
    rw [ha, hb]
    field_simp [hmR.ne']
  have hz : (h * d : ℤ) - Nat.size m - 1 = ((h * d : ℕ) : ℤ) - ((Nat.size m + 1 : ℕ) : ℤ) := by
    push_cast
    ring

  have hloR : (2 : ℝ) ^ (Nat.size m - 1) ≤ m := by exact_mod_cast hlo
  have hhiR : (m : ℝ) < 2 ^ Nat.size m := by exact_mod_cast hhi
  have htwice : (2 : ℝ) ^ Nat.size m ≤ 2 * m := calc
    (2 : ℝ) ^ Nat.size m = 2 ^ (Nat.size m - 1) * 2 := by rw [← pow_succ, hpred]
    _ ≤ 2 * m := by linarith only [hloR]
  have hfour : (2 : ℝ) ^ (h * d) * 4 ≤ m := by
    have hm1R : (2 : ℝ) ^ (h * d + 2) ≤ m := by exact_mod_cast hm1
    rwa [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hm1R

  have haLo : 1 / 4 ≤ alphaOf m := by
    rw [ha, le_div_iff₀ (by positivity), pow_succ]
    linarith only [htwice]
  have haHi : alphaOf m < 1 / 2 := by
    rw [ha, div_lt_iff₀ (by positivity), pow_succ]
    linarith only [hhiR]
  have hbHi : betaOf h d m ≤ 1 / 4 := by
    rw [hb, div_le_iff₀ hmR]
    linarith only [hfour]
  refine ⟨hlo, hhi, hk, Nat.size_le.mpr hm2, ?_, haLo, haHi, ?_, hbHi, ?_, ?_, by linarith only [haHi]⟩
  · rw [hproduct, hz, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [zpow_natCast]
  · rw [hb]
    positivity
  · rw [hproduct, ha, add_div]
  · have hmul := mul_le_mul_of_nonneg_left (show betaOf h d m ≤ 1 by linarith only [hbHi])
        (show 0 ≤ alphaOf m by linarith only [haLo])
    linarith only [hmul]
