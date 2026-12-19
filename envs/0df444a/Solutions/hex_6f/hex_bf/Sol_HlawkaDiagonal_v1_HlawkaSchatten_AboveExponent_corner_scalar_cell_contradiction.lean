-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_scalar_cell_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:20:32.807226+00:00
-- url     : https://prove2.me/submissions/6d13a690-0278-4056-b12c-0e5ce22608d9

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_8b.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_power_upper
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Each original fixed corner comparison contradicts the necessary error inequality on its whole cell. -/
theorem _root_.solution {s hi C Z r d a R Q ell : ℝ}
    (hs : 1 < s) (hshi : s ≤ hi) (hhi : hi ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : (23 / 25 : ℝ) ≤ a) (hQ : 0 ≤ Q)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ d) (hdelta : d ≤ 1 - ell)
    (hr : 0 ≤ r) (hZ : Z ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hC : (2 : ℝ) ^ (1 - 1 / hi) ≤ C)
    (hbase : hi * C * (4 / 25 : ℝ) / (23 / 25 : ℝ) ≤ 1)
    (hZpower : (hi * C * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^ ((hi + 1) / (hi - 1)) ≤ Z)
    (hrpower : r ≤ 2 * (2 / 25 : ℝ) ^ hi)
    (hmargin : Z / (1 - 2 * Z) < (1 + 1 / hi) * (2 * d + r))
    (hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R)
    (hnecessary : ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤
      Q ^ (s + 1) / (1 - 2 * Q ^ (s + 1))) : False := by
  let x := R / (4 / 25 : ℝ)
  let B := hi * C * (4 / 25 : ℝ) / (23 / 25 : ℝ)
  let e := (hi + 1) / (hi - 1)
  let E := Q ^ (s + 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hhi1 : 1 < hi := hs.trans_le hshi
  have hhi0 : 0 < hi := zero_lt_one.trans hhi1
  have hx : x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hR.1 (by norm_num), (div_le_one (by norm_num)).mpr hR.2⟩
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have hx21 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2, sq_nonneg (1 - x)]
  have hC0 : 0 < C := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hC
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he : 2 ≤ e := by
    dsimp only [e]
    apply (le_div_iff₀ (sub_pos.mpr hhi1)).mpr
    linarith only [hhi]
  have hco : s * (2 : ℝ) ^ (1 - 1 / s) ≤ hi * C := by
    have hrec := one_div_le_one_div_of_le hs0 hshi
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [hrec] : 1 - 1 / s ≤ 1 - 1 / hi)
    exact mul_le_mul hshi (hp.trans hC) (Real.rpow_pos_of_pos (by norm_num) _).le hhi0.le
  have hpaid := hangular.trans (mul_le_mul_of_nonneg_right hco hR.1.le)
  have hEupper := mixed_corner_power_upper hs ha hR.1.le hQ (mul_nonneg hhi0.le hC0.le) hpaid
  have hrepr : hi * C * R / (23 / 25 : ℝ) = B * x := by dsimp only [B, x]; ring
  rw [hrepr] at hEupper
  have hBx : 0 ≤ B * x := mul_nonneg hB hx.1.le
  have hBx1 : B * x ≤ 1 := (mul_le_mul_of_nonneg_left hx.2 hB).trans (by simpa only [mul_one] using hbase)
  have heorder : e ≤ (s + 1) / (s - 1) := by
    dsimp only [e]
    apply (div_le_div_iff₀ (sub_pos.mpr hhi1) (sub_pos.mpr hs)).mpr
    nlinarith only [hshi]
  have hchange := Real.rpow_le_rpow_of_exponent_ge' hBx hBx1 (by linarith only [he] : 0 ≤ e) heorder
  have hEx : E ≤ (B * x) ^ e := hEupper.trans hchange
  rw [Real.mul_rpow hB hx.1.le] at hEx
  have hxp := Real.rpow_le_rpow_of_exponent_ge' hx.1.le hx.2 (by norm_num : (0 : ℝ) ≤ 2) he
  rw [Real.rpow_two] at hxp
  have hEZx : E ≤ Z * x ^ 2 := hEx.trans (mul_le_mul hZpower hxp
    (Real.rpow_nonneg hx.1.le e) hZ.1)
  have hE : 0 ≤ E := Real.rpow_nonneg hQ _
  have hEZ : E ≤ Z := hEZx.trans (by nlinarith only [mul_le_mul_of_nonneg_left hx21 hZ.1])
  have hden : 0 < 1 - 2 * Z := by linarith only [hZ.2]
  have hdenE : 1 - 2 * Z ≤ 1 - 2 * E := by linarith only [hEZ]
  have hfrac : E / (1 - 2 * E) ≤ (Z / (1 - 2 * Z)) * x ^ 2 := by
    have h1 := div_le_div_of_nonneg_left hE hden hdenE
    have h2 := div_le_div_of_nonneg_right hEZx hden.le
    have h3 := h1.trans h2
    convert! h3 using 1 <;> ring
  have hsmallbase := Real.rpow_le_rpow_of_exponent_ge'
    (by norm_num : (0 : ℝ) ≤ 2 / 25) (by norm_num : (2 / 25 : ℝ) ≤ 1) hs0.le hshi
  have hrbase : r ≤ 2 * (2 / 25 : ℝ) ^ s :=
    hrpower.trans (mul_le_mul_of_nonneg_left hsmallbase (by norm_num))
  have hxs := Real.rpow_le_rpow_of_exponent_ge' hx.1.le hx.2 hs0.le (hshi.trans hhi)
  rw [Real.rpow_two] at hxs
  have hlow := mul_le_mul hrbase hxs (sq_nonneg x)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (by norm_num) s))
  have hRrepr : R / 2 = (2 / 25 : ℝ) * x := by dsimp only [x]; ring
  have hterm : r * x ^ 2 ≤ 2 * (R / 2) ^ s := by
    rw [hRrepr, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 25) hx.1.le]
    nlinarith only [hlow]
  have hdeltaScaled : d * x ^ 2 ≤ 1 - ell :=
    (by nlinarith only [mul_le_mul_of_nonneg_left hx21 hd] : d * x ^ 2 ≤ d).trans hdelta
  have hcombined : (2 * d + r) * x ^ 2 ≤ 2 * (1 - ell) + 2 * (R / 2) ^ s := by
    nlinarith only [hterm, hdeltaScaled]
  have hq : 1 + 1 / hi ≤ (s + 1) / s := by
    have hh := one_div_le_one_div_of_le hs0 hshi
    field_simp [hs0.ne', hhi0.ne']
    nlinarith only [hshi]
  have hq0 : 0 ≤ 1 + 1 / hi := by positivity
  have htarget0 : 0 ≤ 2 * (1 - ell) + 2 * (R / 2) ^ s := by
    exact add_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hell.2).le)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hR.1.le (by norm_num)) s))
  have hfirst := mul_le_mul_of_nonneg_left hcombined hq0
  have hsecond := mul_le_mul_of_nonneg_right hq htarget0
  have hstrict := mul_lt_mul_of_pos_right hmargin hx2
  change ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤ E / (1 - 2 * E) at hnecessary
  nlinarith only [hfirst, hsecond, hstrict, hnecessary, hfrac]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
