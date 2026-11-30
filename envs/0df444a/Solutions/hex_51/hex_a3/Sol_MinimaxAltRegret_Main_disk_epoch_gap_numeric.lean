-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_epoch_gap_numeric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:15.207113+00:00
-- url     : https://prove2.me/submissions/91c5e796-3d88-46be-80cb-cd74c6a98819

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution (k : ℕ) :
    (1 : ℝ) / 20 ≤ (diskLen k : ℝ) * diskProb k / 2 -
      (diskLen k : ℝ) * diskDelta k * ((1 - diskProb k) - (1 - diskProb k) ^ (diskLen k)) := by
  have hδpos : 0 < diskDelta k := by unfold diskDelta diskScale; positivity
  have hδle : diskDelta k ≤ 1/8 := by
    unfold diskDelta diskScale
    have : ((1:ℝ)/4096)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  set δ := diskDelta k with hδdef
  have hpdef : diskProb k = δ / (1 + δ) := rfl
  set p := diskProb k with hp
  have hp0 : 0 < p := by rw [hpdef]; positivity
  have hp19 : p ≤ 1/9 := by
    rw [hpdef, div_le_iff₀ (by linarith)]; linarith
  have h1p : 0 < 1 - p := by linarith
  have hδp : δ * (1 - p) = p := by
    rw [hpdef]; field_simp; ring
  set n := diskLen k with hn
  have hn1 : (n:ℝ) ≤ 1/(2*p) := Nat.floor_le (by positivity)
  have hn2 : 1/(2*p) < n + 1 := Nat.lt_floor_add_one _
  have hu1 : (n:ℝ) * p ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hn1; nlinarith
  have hu2 : 7/18 < (n:ℝ) * p := by
    rw [div_lt_iff₀ (by positivity)] at hn2; nlinarith
  have hnpos : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hu2; norm_num at hu2
    · exact h
  -- rewrite the expression
  have hpow : (1 - p) ^ n = (1 - p) * (1 - p) ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hexpr : (n : ℝ) * p / 2 - (n:ℝ) * δ * ((1 - p) - (1 - p) ^ n) =
      ((n:ℝ) * p) * ((1 - p) ^ (n - 1) - 1/2) := by
    rw [hpow]
    have : (n:ℝ) * δ * ((1 - p) - (1 - p) * (1 - p) ^ (n - 1)) =
        (n:ℝ) * (δ * (1 - p)) * (1 - (1 - p) ^ (n - 1)) := by ring
    rw [this, hδp]; ring
  rw [hexpr]
  set u := (n:ℝ) * p with hu
  -- (1-p)^(n-1) ≥ exp(-u)
  have hlog : -(p / (1 - p)) ≤ Real.log (1 - p) := by
    have := Real.one_sub_inv_le_log_of_pos h1p
    have e : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by field_simp; ring
    linarith
  have hm : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub hnpos]; simp
  have hpowexp : Real.exp (-u) ≤ (1 - p) ^ (n - 1) := by
    rw [← Real.exp_log (pow_pos h1p (n-1)), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [hm]
    have hn0 : (0:ℝ) ≤ (n:ℝ) - 1 := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hnpos
      linarith
    have h3 : -u ≤ ((n:ℝ) - 1) * (-(p / (1 - p))) := by
      have : ((n:ℝ) - 1) * (p / (1 - p)) ≤ u := by
        rw [mul_div_assoc', div_le_iff₀ h1p, hu]
        nlinarith
      linarith
    nlinarith
  -- Taylor lower bound for exp(-u)
  have hu0 : 0 ≤ u := by linarith
  have hb := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith)
    (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hu0] at hb
  norm_num at hb
  have hexpLB : 1 - u + u^2/2 - u^3/6 - 5*u^4/96 ≤ Real.exp (-u) := by
    have := (abs_le.mp hb).1
    nlinarith
  have hpoly : (1:ℝ)/20 ≤ u * ((1 - u + u^2/2 - u^3/6 - 5*u^4/96) - 1/2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2.le)) hu0,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2.le)) (mul_nonneg hu0 hu0)]
  nlinarith
