-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_power_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:56:05.347185+00:00
-- url     : https://prove2.me/submissions/0006ae1f-d6c6-4839-b6d1-9ae5036fd7f5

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

/-- The mixed angular inequality pays the original variable-exponent row-error bound. -/
theorem _root_.solution {s a R Q c : ℝ} (hs : 1 < s)
    (ha : (23 / 25 : ℝ) ≤ a) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hangular : a * Q ^ (s - 1) ≤ c * R) :
    Q ^ (s + 1) ≤ (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) := by
  have ha0 : 0 < a := by linarith only [ha]
  have he : 0 < s - 1 := sub_pos.mpr hs
  have hq : 0 < (s + 1) / (s - 1) := div_pos (by linarith only [hs]) he
  have hbase : Q ^ (s - 1) ≤ c * R / (23 / 25 : ℝ) := by
    have hfirst : Q ^ (s - 1) ≤ c * R / a :=
      (le_div_iff₀ ha0).mpr (by nlinarith only [hangular])
    exact hfirst.trans (div_le_div_of_nonneg_left (mul_nonneg hc hR) (by norm_num) ha)
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hQ _) hbase hq.le
  rw [← Real.rpow_mul hQ] at hp
  have hid : (s - 1) * ((s + 1) / (s - 1)) = s + 1 := by field_simp [he.ne']
  rw [hid] at hp
  exact hp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
