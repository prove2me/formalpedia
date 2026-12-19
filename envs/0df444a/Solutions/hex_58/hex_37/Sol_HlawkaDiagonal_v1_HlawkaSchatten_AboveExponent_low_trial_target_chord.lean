-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.low_trial_target_chord
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:28:24.838003+00:00
-- url     : https://prove2.me/submissions/6c601661-d54e-4c73-9c45-84ba637a3ba6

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

/-- The original trial line lies below its original two-knot chord plus the original epsilon. -/
private theorem low_trial_line_chord_error {t : ℝ} (ht : 0 < t) :
    (29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t ≤
      (8657 / 20000 : ℝ) + (969 / 1000 : ℝ) * t + (9 / 2500 : ℝ) := by
  have hquad : 0 ≤ (969 / 1000 : ℝ) * t ^ 2 - (10509 / 10000 : ℝ) * t + (57 / 200 : ℝ) := by
    nlinarith only [sq_nonneg ((1938 / 1000 : ℝ) * t - (10509 / 10000 : ℝ))]
  have hdiv : (2109 / 2000 : ℝ) - (969 / 1000 : ℝ) * t - (9 / 2500 : ℝ) ≤
      (57 / 200 : ℝ) / t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith only [hquad]
  linarith only [hdiv]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original two low knot values have exactly the stated reciprocal-variable chord. -/
private theorem low_trial_line_chord_identity {t a b : ℝ} (hab : a + b = 1)
    (ht : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ)) :
    a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ) =
      (8657 / 20000 : ℝ) + (969 / 1000 : ℝ) * t := by
  linarith only [hab, ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Since the actual input sum is at least one, the SAME original epsilon pays the target chord. -/
theorem _root_.solution {t a b S B : ℝ} (ht0 : 0 < t)
    (hab : a + b = 1) (ht : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ))
    (hS : 1 ≤ S) :
    a * (((2 - (20057 / 20000 : ℝ) - 9 / 2500) * S) + 20057 / 20000 + 9 / 2500 + B) +
      b * (((2 - (18347 / 20000 : ℝ) - 9 / 2500) * S) + 18347 / 20000 + 9 / 2500 + B) ≤
    (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) * S +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) + B := by
  have hc := low_trial_line_chord_identity hab ht
  have he := low_trial_line_chord_error ht0
  have hpaid := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hS)
  have hchord : a * (((2 - (20057 / 20000 : ℝ) - 9 / 2500) * S) +
      20057 / 20000 + 9 / 2500 + B) +
      b * (((2 - (18347 / 20000 : ℝ) - 9 / 2500) * S) + 18347 / 20000 + 9 / 2500 + B) =
      (2 - (a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ)) - 9 / 2500) * S +
        (a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ)) + 9 / 2500 + B := by
    have h := congrArg (fun x : ℝ => x * (2 * S - (9 / 2500 : ℝ) * S + 9 / 2500 + B)) hab
    nlinarith only [h]
  rw [hchord, hc]
  nlinarith only [hpaid]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
