-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_power_lt_length
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:56:11.483368+00:00
-- url     : https://prove2.me/submissions/070a5ac5-250c-4dc1-8732-1b66f0628811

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

/-- The original bootstrap bound is smaller than R on the whole original short-length interval. -/
theorem _root_.solution {s R c : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (hc : c ∈ Set.Icc (0 : ℝ) (283 / 100)) :
    (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) < R := by
  let B := c * R / (23 / 25 : ℝ)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hc.1 hR.1.le) (by norm_num)
  have hprod := mul_le_mul hc.2 hR.2 hR.1.le (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have hB1 : B ≤ 1 := by dsimp only [B]; norm_num; nlinarith only [hprod]
  have hq : (3 : ℝ) ≤ (s + 1) / (s - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    linarith only [hs2]
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hB hB1 (by norm_num : (0 : ℝ) ≤ 3) hq
  rw [Real.rpow_ofNat] at hpow
  have hbase : B ≤ (283 / 92 : ℝ) * R := by
    have hm := mul_le_mul_of_nonneg_right hc.2 hR.1.le
    dsimp only [B]
    norm_num
    nlinarith only [hm]
  have hcube := pow_le_pow_left₀ hB hbase 3
  have hR2 := pow_le_pow_left₀ hR.1.le hR.2 2
  have hratio : (283 / 92 : ℝ) ^ 3 * R ^ 2 < 1 := by nlinarith only [hR2]
  have hstrict := mul_pos hR.1 (sub_pos.mpr hratio)
  have hlast : ((283 / 92 : ℝ) * R) ^ 3 < R := by nlinarith only [hstrict]
  exact (hpow.trans hcube).trans_lt hlast
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
