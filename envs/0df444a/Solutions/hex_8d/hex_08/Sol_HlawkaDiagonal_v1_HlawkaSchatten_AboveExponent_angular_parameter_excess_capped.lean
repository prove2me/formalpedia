-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.angular_parameter_excess_capped
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:21:13.443074+00:00
-- url     : https://prove2.me/submissions/29ff898c-5637-4260-9ec2-f2dec776ce57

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

/-- The original primed angular excess has its exact same-budget formula. -/
private theorem angular_parameter_excess_identity {ell ell' y z r : ℝ} (hell : ell < 2)
    (hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * r) :
    ell' * y + (2 - ell') * z - (2 + (2 - ell') * r) =
      2 * (ell' - ell) * (y - 1) / (2 - ell) := by
  have hA : 2 - ell ≠ 0 := (sub_pos.mpr hell).ne'
  apply (eq_div_iff hA).mpr
  have hh := congrArg (fun v : ℝ => (2 - ell') * v) hbudget
  nlinarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original capped D multiplier pays exactly its own share of the one-sided correction. -/
theorem _root_.solution {s ell ell' y z r D : ℝ} (hs : 0 < s)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1) (hprime : ell ≤ ell')
    (hy : y ≤ 1 / ell) (hD : D ∈ Set.Icc (0 : ℝ) (1 / s))
    (hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * r) :
    D * (ell' * y + (2 - ell') * z - (2 + (2 - ell') * r)) ≤
      (ell' - ell) * (2 * (1 - ell) / (s * (2 - ell) * ell)) := by
  have hA : 0 < 2 - ell := by linarith only [hell.2]
  have hInv : 0 ≤ 1 / ell - 1 := by
    have hh := (one_lt_div hell.1).mpr hell.2
    linarith only [hh]
  have h1 := mul_le_mul_of_nonneg_left (show y - 1 ≤ 1 / ell - 1 by linarith only [hy]) hD.1
  have h2 := mul_le_mul_of_nonneg_right hD.2 hInv
  have hsmall : D * (y - 1) ≤ (1 - ell) / (s * ell) := by
    have he : (1 / s) * (1 / ell - 1) = (1 - ell) / (s * ell) := by
      field_simp [hs.ne', hell.1.ne']
      <;> ring
    exact h1.trans (h2.trans_eq he)
  have hcoef : 0 ≤ 2 * (ell' - ell) / (2 - ell) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsmall hcoef
  rw [angular_parameter_excess_identity (by linarith only [hell.2] : ell < 2) hbudget]
  convert! hscaled using 1 <;> field_simp [hA.ne', hs.ne', hell.1.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
