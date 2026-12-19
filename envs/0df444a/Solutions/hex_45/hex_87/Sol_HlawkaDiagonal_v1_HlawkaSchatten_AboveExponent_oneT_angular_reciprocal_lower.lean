-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_angular_reciprocal_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:17:22.136578+00:00
-- url     : https://prove2.me/submissions/5b686071-8daa-4e20-9ed9-e6ee369cc6bf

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

/-- The same positive-column angles give the original explicit z-dependent lower bound. -/
theorem _root_.solution {s x g z : ℝ} (hs : 2 ≤ s)
    (hx : 0 ≤ x) (hg : 0 ≤ g) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hangular : x ^ s + g ^ s = 1 + z ^ s) :
    2 / (3 ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤
      1 / (x ^ (s / (s - 1)) + g ^ (s / (s - 1)) + 1 / 2 ^ (1 / (s - 1))) ^ (s - 1) := by
  let e := s - 1
  let W := x ^ (s / e) + g ^ (s / e)
  let K := (2 : ℝ) ^ (1 / e)
  let T := (1 + z ^ 2) ^ (1 / e)
  let A := 1 + 2 * T
  let D := W + 1 / K
  let B := (3 : ℝ) ^ e * (1 + 2 * z ^ 2 / 3)
  have hs0 : 0 < s := by linarith only [hs]
  have he : 0 < e := by dsimp only [e]; linarith only [hs]
  have hr0 : 0 ≤ 1 / e := (one_div_pos.mpr he).le
  have hr1 : 1 / e ≤ 1 := (div_le_one he).mpr (by dsimp only [e]; linarith only [hs])
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hW : 0 ≤ W := add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hg _)
  have hD : 0 < D := add_pos_of_nonneg_of_pos hW (one_div_pos.mpr hK)
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < A := by dsimp only [A]; linarith only [hT]
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  have hzpow : z ^ s ≤ z ^ 2 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge' hz.1 hz.2 (by norm_num : (0 : ℝ) ≤ 2) hs
    simpa only [Real.rpow_two] using hh
  have hconc := (Real.concaveOn_rpow hr0 hr1).2 (Real.rpow_nonneg hx s) (Real.rpow_nonneg hg s)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hg] at hconc
  have hexp : s * (1 / e) = s / e := by ring
  simp only [hexp] at hconc
  have hbase : (1 / 2) * x ^ s + (1 / 2) * g ^ s ≤ (1 + z ^ 2) / 2 := by
    nlinarith only [hangular, hzpow]
  have hmean := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / 2) * x ^ s + (1 / 2) * g ^ s) hbase hr0
  have hWmean : W / 2 ≤ ((1 + z ^ 2) / 2) ^ (1 / e) := by
    dsimp only [W]
    nlinarith only [hconc, hmean]
  rw [Real.div_rpow (by positivity : 0 ≤ 1 + z ^ 2) (by norm_num)] at hWmean
  have hDA : D ≤ A / K := by
    change W / 2 ≤ T / K at hWmean
    change W + 1 / K ≤ (1 + 2 * T) / K
    rw [add_div, mul_div_assoc]
    nlinarith only [hWmean]
  have hpower := Real.rpow_le_rpow hD.le hDA he.le
  rw [Real.div_rpow hA.le hK.le] at hpower
  have hKpow : K ^ e = 2 := by
    dsimp only [K]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel he.ne', Real.rpow_one]
  rw [hKpow] at hpower
  have hconc3 := (Real.concaveOn_rpow hr0 hr1).2
    (by change (0 : ℝ) ≤ 1; exact zero_le_one)
    (by change (0 : ℝ) ≤ 1 + z ^ 2; positivity) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc3
  have hAmean : A / 3 ≤ (1 + 2 * z ^ 2 / 3) ^ (1 / e) := by
    dsimp only [A, T]
    convert hconc3 using 1 <;> congr 1 <;> ring
  have hraise3 := Real.rpow_le_rpow (div_nonneg hA.le (by norm_num)) hAmean he.le
  rw [Real.div_rpow hA.le (by norm_num), ← Real.rpow_mul (by positivity : 0 ≤ 1 + 2 * z ^ 2 / 3),
    one_div_mul_cancel he.ne', Real.rpow_one] at hraise3
  have hAB : A ^ e ≤ B := by
    dsimp only [B]
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) e)).mp hraise3).trans_eq
      (mul_comm _ _)
  have hfinal : 2 * D ^ e ≤ B := by nlinarith only [hpower, hAB]
  change 2 / B ≤ 1 / D ^ e
  exact (div_le_div_iff₀ hB (Real.rpow_pos_of_pos hD e)).mpr (by simpa only [one_mul] using hfinal)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
