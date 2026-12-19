-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_endpoint_root_reserve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:20:54.078268+00:00
-- url     : https://prove2.me/submissions/91ea43b3-87c2-45cd-b908-71a4b30845f9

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
import Theorems.hex_29.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_rpow_deficit
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original long T endpoint product is strictly above one on the full short corner. -/
theorem _root_.solution {p R a W : ℝ} (hp : (8 / 3 : ℝ) ≤ p)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (hW : W ∈ Set.Ico (0 : ℝ) R)
    (ha : 1 + R / 2 < a + R) :
    1 < (a + R) * (1 - W) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hbase : 0 < 1 + R / 2 := by linarith only [hR.1]
  have hAR : 0 < a + R := hbase.trans ha
  have hRW : 0 < 1 - W := by linarith only [hW.2, hR.2]
  have hR1 : 0 < 1 - R := by linarith only [hR.2]
  have hber := corner_rpow_deficit (by linarith only [hp] : 1 ≤ p) hbase.le
  have hweighted := mul_nonneg (sub_nonneg.mpr hp) hR.1.le
  have hpower : 1 + (4 / 3 : ℝ) * R ≤ (1 + R / 2) ^ p := by
    nlinarith only [hber, hweighted]
  have hproduct := mul_le_mul_of_nonneg_right hpower hR1.le
  have hstrict := mul_pos hR.1 (show 0 < 1 - 4 * R by linarith only [hR.2])
  have hreserve : 1 < (1 + R / 2) ^ p * (1 - R) := by
    nlinarith only [hproduct, hstrict]
  have hab := Real.rpow_le_rpow hbase.le ha.le hp0.le
  have hcost := mul_le_mul hab (show 1 - R ≤ 1 - W by linarith only [hW.2]) hR1.le
    (Real.rpow_pos_of_pos hAR p).le
  have hfull : 1 < (a + R) ^ p * (1 - W) := hreserve.trans_le hcost
  let L := (1 - W) ^ (1 / p)
  have hL : 0 < L := Real.rpow_pos_of_pos hRW _
  have hLp : L ^ p = 1 - W := by
    dsimp only [L]
    rw [← Real.rpow_mul hRW.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  by_contra hn
  have hbound := Real.rpow_le_rpow (mul_pos hAR hL).le (le_of_not_gt hn) hp0.le
  rw [Real.mul_rpow hAR.le hL.le, hLp, Real.one_rpow] at hbound
  exact (not_lt_of_ge hbound) hfull
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
