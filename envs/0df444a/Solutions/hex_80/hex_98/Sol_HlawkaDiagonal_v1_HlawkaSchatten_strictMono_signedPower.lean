-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.strictMono_signedPower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:41.878483+00:00
-- url     : https://prove2.me/submissions/a2707d11-3003-4cef-854b-56fc7ea718bd

import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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

namespace HlawkaDiagonal_v1.HlawkaSchatten
open Filter
open scoped Topology
/-- Signed positive powers are strictly increasing. -/
theorem _root_.solution {q : ℝ} (hq : 0 < q) : StrictMono (_root_.HlawkaSchatten.signedPower q) := by
  intro x y hxy
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · have hpow := Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) hq
      simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, sign_neg hy, SignType.coe_neg,
        SignType.coe_one, neg_mul, one_mul, abs_of_neg hx, abs_of_neg hy]
      linarith
    · have hy0 : 0 ≤ y := le_of_not_gt hy
      have hxpow : 0 < (-x) ^ q := Real.rpow_pos_of_pos (neg_pos.mpr hx) q
      simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul,
        one_mul, abs_of_neg hx]
      have hynonneg : 0 ≤ (SignType.sign y : ℝ) * |y| ^ q := by
        rcases hy0.eq_or_lt with rfl | hypos
        · simp
        · rw [sign_pos hypos]
          simp only [SignType.coe_one, one_mul]
          exact Real.rpow_nonneg (abs_nonneg y) q
      linarith
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    have hy : 0 < y := hx0.trans_lt hxy
    rcases hx0.eq_or_lt with rfl | hxpos
    · simp only [_root_.HlawkaSchatten.signedPower, sign_zero, SignType.coe_zero, zero_mul, sign_pos hy,
        SignType.coe_one, one_mul]
      exact Real.rpow_pos_of_pos (abs_pos.mpr hy.ne') q
    · have hpow := Real.rpow_lt_rpow hxpos.le hxy hq
      simpa [_root_.HlawkaSchatten.signedPower, sign_pos hxpos, sign_pos hy, abs_of_pos hxpos, abs_of_pos hy]
        using hpow
end HlawkaDiagonal_v1.HlawkaSchatten
