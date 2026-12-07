-- Prove2me | solution 1 for Helfgott.phi_mass_Ioo_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T14:22:03.025138+00:00
-- url     : https://prove2.me/submissions/b5fbaa67-5e0e-4afe-80e0-412b6a898f46

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open Real Set MeasureTheory Filter Topology
open Helfgott

private theorem integrable_phi_local : Integrable phi := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  unfold phi
  change t ^ (2 : ℝ) * rexp (-(1 / 2 : ℝ) * t ^ 2) = t ^ 2 * rexp (-(t ^ 2) / 2)
  rw [Real.rpow_two]
  congr 1 <;> ring

theorem solution {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    (∫ w in Set.Ioo 0 w₀, phi w) ≤ w₀ ^ 3 / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw₀]
  have h : ∫ w in (0:ℝ)..w₀, phi w ≤ ∫ w in (0:ℝ)..w₀, w ^ 2 := by
    refine intervalIntegral.integral_mono_on hw₀ (integrable_phi_local.intervalIntegrable)
      ((continuous_pow 2).intervalIntegrable _ _) fun w _ => ?_
    unfold phi
    have : rexp (-w ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [sq_nonneg w]
  rw [integral_pow] at h
  linarith [show (w₀ ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1 : ℝ) = w₀ ^ 3 / 3 by norm_num]
