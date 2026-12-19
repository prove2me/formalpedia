-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_coupled_reciprocal_deficits
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:12.313279+00:00
-- url     : https://prove2.me/submissions/d5007df1-6996-4a44-93ca-5ed240009138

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem reciprocal_power_jensen {e u v : ℝ} (he : 1 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤
      (1 / (1 + u ^ (1 / e)) ^ e + 1 / (1 + v ^ (1 / e)) ^ e) / 2 := by
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hr0 : 0 ≤ 1 / e := (one_div_pos.mpr he0).le
  have hr1 : 1 / e ≤ 1 := (div_le_one he0).mpr he
  let B := 1 + u ^ (1 / e)
  let C := 1 + v ^ (1 / e)
  let M := (u + v) / 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC : 0 < B + C := add_pos hB hC
  have hM : 0 < 1 + M ^ (1 / e) := by positivity
  have hc := (Real.concaveOn_rpow hr0 hr1).2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmean : (u ^ (1 / e) + v ^ (1 / e)) / 2 ≤ M ^ (1 / e) := by
    convert hc using 1 <;> congr 1 <;> ring
  have hden : 1 / (1 + M ^ (1 / e)) ≤ 2 / (B + C) := by
    apply (div_le_div_iff₀ hM hBC).mpr
    dsimp only [B, C]
    linarith only [hmean]
  have hharm : 2 / (B + C) ≤ (1 / B + 1 / C) / 2 := by
    apply (div_le_div_iff₀ hBC (by norm_num : (0 : ℝ) < 2)).mpr
    apply (mul_le_mul_iff_right₀ (mul_pos hB hC)).mp
    have hid : (1 / B + 1 / C) * (B + C) * (B * C) - 4 * (B * C) = (B - C) ^ 2 := by
      field_simp [hB.ne', hC.ne']
      <;> ring
    nlinarith only [hid, sq_nonneg (B - C)]
  have hrec : 1 / (1 + M ^ (1 / e)) ≤ (1 / 2) * (1 / B) + (1 / 2) * (1 / C) := by
    linarith only [hden.trans hharm]
  have hpower := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (1 + M ^ (1 / e))) hrec he0.le
  have hconv := (convexOn_rpow he).2 (by positivity : 0 ≤ 1 / B)
    (by positivity : 0 ≤ 1 / C) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hfinal := hpower.trans hconv
  rw [Real.div_rpow (by norm_num) hM.le, Real.div_rpow (by norm_num) hB.le,
    Real.div_rpow (by norm_num) hC.le] at hfinal
  simp only [Real.one_rpow] at hfinal
  change 1 / (1 + M ^ (1 / e)) ^ e ≤ (1 / B ^ e + 1 / C ^ e) / 2
  linarith only [hfinal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The crossed two-deficit comparison from the original one-positive-column proof. -/
theorem _root_.solution {e u v : ℝ} (he : 1 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤
      u / (1 + v ^ (1 / e)) ^ e + v / (1 + u ^ (1 / e)) ^ e := by
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hr0 : 0 ≤ 1 / e := (one_div_pos.mpr he0).le
  let B := (1 + u ^ (1 / e)) ^ e
  let C := (1 + v ^ (1 / e)) ^ e
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcross : 0 ≤ (v - u) * (1 / B - 1 / C) := by
    rcases le_total u v with huv | hvu
    · have hbase := Real.rpow_le_rpow hu huv hr0
      have hpow : B ≤ C := Real.rpow_le_rpow (by positivity) (by linarith only [hbase]) he0.le
      exact mul_nonneg (sub_nonneg.mpr huv)
        (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hB hpow))
    · have hbase := Real.rpow_le_rpow hv hvu hr0
      have hpow : C ≤ B := Real.rpow_le_rpow (by positivity) (by linarith only [hbase]) he0.le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hvu)
        (sub_nonpos.mpr (div_le_div_of_nonneg_left (by norm_num) hC hpow))
  have hj := mul_le_mul_of_nonneg_left (reciprocal_power_jensen he hu hv) (add_nonneg hu hv)
  change (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤ u / C + v / B
  change (u + v) * (1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e) ≤
    (u + v) * ((1 / B + 1 / C) / 2) at hj
  have heq : (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e =
      (u + v) * (1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e) := by ring
  rw [heq]
  have halg : (u + v) * ((1 / B + 1 / C) / 2) ≤ u / C + v / B := by
    simp only [div_eq_mul_inv, one_mul] at hcross ⊢
    nlinarith only [hcross]
  exact hj.trans halg
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
