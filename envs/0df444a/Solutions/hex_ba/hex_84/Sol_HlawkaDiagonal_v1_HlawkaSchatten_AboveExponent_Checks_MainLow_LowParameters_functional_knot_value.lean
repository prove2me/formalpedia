-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.functional_knot_value
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:13:37.967564+00:00
-- url     : https://prove2.me/submissions/af8b9865-15df-4200-95e3-e357e7962f51

import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- All four original D children and their exact offset retain their full value. -/
private theorem LowParameters.dBranch_knot_value (P : LowParameters) (knot : ℕ)
    (i : Fin 3) (d : ℚ) (y : ℕ → ℝ) :
    (P.dBranch knot i d).value y = P.dFunctional (lowKnotT knot) i (d : ℝ) y := by
  by_cases hk : knot = 0
  all_goals
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, LowParameters.dBranch, BranchSignature.value, LowParameters.dFunctional,
      LowParameters.scalar, RequestSignature.value,
      HlawkaSchatten.AboveExponent.Checks.Support.cappedValue, LowParameters.scalarFunctional,
      lowPenaltyAlpha, lowPenaltyBeta, knotK, knotR, knotL, Fin.sum_univ_succ, Finset.sum_range_succ, lowKnotT, knotS, hk]
    <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Both original T alternatives retain every requested scalar and the exact H=1 constant. -/
private theorem LowParameters.tBranch_knot_value (P : LowParameters) (knot : ℕ)
    (b : Fin 2) (y : ℕ → ℝ) :
    (P.tBranch knot (P.endpoints b)).value y =
      P.tFunctional (lowKnotT knot) (P.endpoints b) y := by
  by_cases hk : knot = 0 <;> fin_cases b <;> cases hkind : P.kind
  all_goals
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, LowParameters.tBranch, BranchSignature.value, LowParameters.tFunctional,
      LowParameters.endpoints, hkind, LowParameters.scalar,
      RequestSignature.value, HlawkaSchatten.AboveExponent.Checks.Support.cappedValue,
      LowParameters.scalarFunctional, lowPenaltyAlpha, lowPenaltyBeta, knotK, knotR,
      Fin.sum_univ_succ, Finset.sum_range_succ, lowKnotT, knotS, knotL, hk]
    <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original literal row is exactly the common full functional at either closed knot. -/
theorem _root_.solution (P : LowParameters) (knot : ℕ)
    (b : Fin 2) (y : ℕ → ℕ → ℝ) :
    (P.expectedSignature knot).value (lowChoose b) y = P.functional (lowKnotT knot) b y := by
  fin_cases b
  all_goals
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, LowParameters.expectedSignature, RowSignature.value, lowChoose,
      LowParameters.functional, LowParameters.dBranch_knot_value,
      LowParameters.tBranch_knot_value, Finset.sum_range_succ]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
