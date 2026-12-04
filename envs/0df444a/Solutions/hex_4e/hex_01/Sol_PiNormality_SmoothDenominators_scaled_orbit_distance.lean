-- Prove2me | solution 1 for PiNormality.SmoothDenominators.scaled_orbit_distance
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:43:31.682535+00:00
-- url     : https://prove2.me/submissions/4d2673ce-d7f9-4299-b4db-5b4ab0ac001d

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_9d.hex_5c.Thm_PiNormality_SmoothDenominators_scaled_lower_bound

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators
open PiNormality.SmoothDenominators
theorem solution (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {b H : ℕ} (hb : 2 ≤ b) (hH : 0 < H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b : ℝ) ^ (-(ε * n)) < |(b : ℝ) ^ n * ((H : ℝ) * Real.pi) - (p : ℝ)| := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hHone : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  filter_upwards [scaled_lower_bound powerBound hb hH (v := 1 + ε) (by linarith)] with n hn
  intro p
  have hbpow : 0 < (b : ℝ) ^ n := pow_pos hbpos _
  have hq : 0 < (H : ℝ) * (b : ℝ) ^ n := mul_pos hHpos hbpow
  have hmul : (b : ℝ) ^ (-(ε * n)) =
      (b : ℝ) ^ (-(1 + ε) * n) * (b : ℝ) ^ n := by
    rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_add hbpos]
    congr 1
    ring
  have heq : |(b : ℝ) ^ n * ((H : ℝ) * Real.pi) - (p : ℝ)| =
      |Real.pi - (p : ℝ) / ((H : ℝ) * (b : ℝ) ^ n)| * ((H : ℝ) * (b : ℝ) ^ n) := by
    rw [← abs_of_pos hq, ← abs_mul]
    congr 1
    rw [abs_of_pos hq]
    field_simp
  rw [heq, hmul]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (hn p) hq)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbpow.le hHone)
    (Real.rpow_nonneg hbpos.le _)
