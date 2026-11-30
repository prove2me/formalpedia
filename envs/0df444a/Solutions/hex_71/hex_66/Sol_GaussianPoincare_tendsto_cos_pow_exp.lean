-- Prove2me | solution 1 for GaussianPoincare.tendsto_cos_pow_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:36.261577+00:00
-- url     : https://prove2.me/submissions/f0265dc6-9ee6-4881-840f-b768dbf1fa99

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_d8.hex_ac.Thm_GaussianPoincare_tendsto_pow_exp_of_isLittleO

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (t : ℝ) :
    Tendsto (fun n : ℕ => (Complex.ofReal (Real.cos (t / Real.sqrt n)))^n) atTop
      (𝓝 (Complex.exp (-(t^2 / 2)))) := by
  apply tendsto_pow_exp_of_isLittleO (-(↑t^2 / 2))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Use cos(x) = 1 - x²/2 + O(x⁴) and eventually |t/√n| ≤ 1
  filter_upwards [eventually_ge_atTop (max (Nat.ceil (t^2) + 1) (Nat.ceil (|t|^4 * (5/96) / c) + 1))]
    with n hn
  have hn1 : n ≥ Nat.ceil (t^2) + 1 := le_of_max_le_left hn
  have hn2 : n ≥ Nat.ceil (|t|^4 * (5/96) / c) + 1 := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn1
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp this))
  have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- |t/√n| ≤ 1
  have hsmall : |t / Real.sqrt n| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by
      have h1 : t^2 ≤ Nat.ceil (t^2) := Nat.le_ceil _
      have h2 : (Nat.ceil (t^2) : ℝ) + 1 ≤ n := by exact_mod_cast hn1
      linarith)
  -- Use Real.cos_bound
  have hcos := Real.cos_bound hsmall
  have hxsq : (t / Real.sqrt n)^2 = t^2 / n := by rw [div_pow, Real.sq_sqrt hn_nonneg]
  have heq : Complex.ofReal (Real.cos (t / Real.sqrt n)) - (1 + -((t : ℂ)^2 / 2) / n) =
      Complex.ofReal (Real.cos (t / Real.sqrt n) - (1 - (t / Real.sqrt n)^2/2)) := by
    simp only [ofReal_sub, ofReal_one, hxsq]; push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hbound : |t|^4 * (5/96) / c ≤ n := by
    have h1 : (Nat.ceil (|t|^4 * (5/96) / c) : ℝ) + 1 ≤ n := by exact_mod_cast hn2
    have h2 : |t|^4 * (5/96) / c ≤ Nat.ceil (|t|^4 * (5/96) / c) := Nat.le_ceil _
    linarith
  have hsqrt4 : Real.sqrt n ^ 4 = n^2 := by
    have h1 : Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hn_nonneg, sq]
  calc |Real.cos (t / Real.sqrt n) - (1 - (t / Real.sqrt n)^2/2)|
      ≤ |t / Real.sqrt n|^4 * (5/96) := hcos
    _ = |t|^4 / n^2 * (5/96) := by
        rw [abs_div, abs_of_pos hsqrt_pos, div_pow, hsqrt4]
    _ ≤ c / n := by
        -- We need: |t|^4 / n² * (5/96) ≤ c / n
        -- From hbound: |t|^4 * (5/96) / c ≤ n, so |t|^4 * (5/96) ≤ c * n
        have h1 : |t|^4 * (5/96) ≤ c * n := by
          have hcne : c ≠ 0 := ne_of_gt hc
          calc |t|^4 * (5/96) = |t|^4 * (5/96) / c * c := by field_simp
            _ ≤ n * c := mul_le_mul_of_nonneg_right hbound (le_of_lt hc)
            _ = c * n := mul_comm _ _
        -- |t|^4 / n² * (5/96) = |t|^4 * (5/96) / n² ≤ c * n / n² = c / n
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        calc |t|^4 / (n : ℝ)^2 * (5/96)
            = |t|^4 * (5/96) / n^2 := by ring
          _ ≤ c * n / n^2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
          _ = c / n := by field_simp
    _ ≤ c * ‖(1 : ℝ) / n‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos), one_div, div_eq_mul_inv]
end GaussianPoincare
