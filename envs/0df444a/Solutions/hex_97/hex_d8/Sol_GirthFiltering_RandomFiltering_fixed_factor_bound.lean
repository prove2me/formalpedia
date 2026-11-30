-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.fixed_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:08:08.735535+00:00
-- url     : https://prove2.me/submissions/a3d8808a-d48c-42f5-a041-3364e78f47c9

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal
open GirthFiltering.RandomFiltering

theorem solution (k : ℝ) (hk : 1 < k) (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((q : ℝ) + 1) * Real.rpow (sizeFactor n q) (1 / (k - 1)) ≤
      2 * Real.rpow 24 (1 / (k - 1)) * Real.rpow (q : ℝ) (1 + 2 / (k - 1)) *
        Real.rpow (n : ℝ) (1 / (k - 1)) := by
  set a : ℝ := 1 / (k - 1) with ha
  have hk1 : 0 < k - 1 := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hsF0 : 0 ≤ sizeFactor n q := by unfold sizeFactor; positivity
  have hsF : sizeFactor n q ≤ 24 * ((q : ℝ) ^ 2 * n) := by
    unfold sizeFactor
    have : (2 * (q : ℝ) + 1) ≤ 3 * q := by linarith
    have h0 : 0 ≤ 8 * (q : ℝ) * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have h1 : Real.rpow (sizeFactor n q) a ≤ Real.rpow (24 * ((q : ℝ) ^ 2 * n)) a :=
    Real.rpow_le_rpow hsF0 hsF ha0
  have h2 : Real.rpow (24 * ((q : ℝ) ^ 2 * n)) a =
      Real.rpow 24 a * (Real.rpow (q : ℝ) (2 * a) * Real.rpow (n : ℝ) a) := by
    show (24 * ((q : ℝ) ^ 2 * n)) ^ a = (24 : ℝ) ^ a * ((q : ℝ) ^ (2 * a) * (n : ℝ) ^ a)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hn0.le]
    rw [Real.rpow_mul hq0.le]
    norm_cast
  have h3 : Real.rpow (q : ℝ) (1 + 2 * a) = q * Real.rpow (q : ℝ) (2 * a) := by
    show (q : ℝ) ^ (1 + 2 * a) = q * (q : ℝ) ^ (2 * a)
    rw [Real.rpow_add hq0, Real.rpow_one]
  have h2a : 2 / (k - 1) = 2 * a := by rw [ha]; ring
  rw [h2a, h3]
  have hp1 : 0 ≤ Real.rpow (sizeFactor n q) a := Real.rpow_nonneg hsF0 _
  have hp2 : 0 ≤ Real.rpow 24 a := Real.rpow_nonneg (by norm_num) _
  have hp3 : 0 ≤ Real.rpow (q : ℝ) (2 * a) := Real.rpow_nonneg hq0.le _
  have hp4 : 0 ≤ Real.rpow (n : ℝ) a := Real.rpow_nonneg hn0.le _
  calc ((q : ℝ) + 1) * Real.rpow (sizeFactor n q) a
      ≤ (2 * q) * (Real.rpow 24 a * (Real.rpow (q : ℝ) (2 * a) * Real.rpow (n : ℝ) a)) := by
        rw [← h2]
        exact mul_le_mul (by linarith) h1 hp1 (by positivity)
    _ = _ := by ring
