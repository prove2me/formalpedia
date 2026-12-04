-- Prove2me | solution 1 for PiPower.orbit_log_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:38.966546+00:00
-- url     : https://prove2.me/submissions/81eca3d0-074c-49db-8001-363db2184bad

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (havoid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ) ^ (-(ε * n)) < nearestIntegerDistance ((b : ℝ) ^ n * x)) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * x)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro n
    have hdist : nearestIntegerDistance ((b : ℝ) ^ n * x) ≤ 1 :=
      (abs_sub_round _).trans (by norm_num)
    exact ha.trans_le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) hdist))
      (mul_nonneg (Nat.cast_nonneg n) hlog.le))
  · intro ε hε
    filter_upwards [havoid ε hε, eventually_gt_atTop (0 : ℕ)] with n hdist hn
    have h := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hb') _) hdist
    rw [Real.log_rpow (zero_lt_one.trans hb')] at h
    apply (div_lt_iff₀ (mul_pos (show (0 : ℝ) < n by exact_mod_cast hn) hlog)).mpr
    linarith only [h]
