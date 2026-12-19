-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.low_checked_support
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:26:34.793485+00:00
-- url     : https://prove2.me/submissions/f9f63b2e-ccb6-4487-a0af-fc8b7654967a

import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_a0.hex_54.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowShape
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
import Theorems.hex_e1.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_checked_support_from_signature
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Both original T alternatives and both D branches are valid at every original low formula. -/
private theorem LowParameters.low_choice_valid (P : LowParameters) (knot : ℕ) (b : Fin 2) :
    (P.expectedSignature knot).ChoiceValid (lowChoose b) := by
  intro i hi
  change i < 3 at hi
  interval_cases i
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, RowSignature.column, lowChoose, LowParameters.expectedSignature]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, RowSignature.column, lowChoose, LowParameters.expectedSignature]
  · simpa [RowSignature.column, lowChoose, LowParameters.expectedSignature] using b.isLt
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Every original requested scalar is inside its literal D or projected T interval. -/
private theorem LowParameters.low_argument_domains (P : LowParameters) (knot : ℕ) (b : Fin 2)
    (y : ℕ → ℕ → ℝ)
    (hD0 : ∀ j, j < 4 → 0 ≤ y 0 j ∧ y 0 j ≤ (if j = 0 then 2 else 1))
    (hD1 : ∀ j, j < 4 → 0 ≤ y 1 j ∧ y 1 j ≤ (if j = 0 then 2 else 1))
    (hT : ∀ j, j < 3 → (P.endpoints b : ℝ) ≤ y 2 j ∧ y 2 j ≤ 1) :
    (P.expectedSignature knot).Domains (lowChoose b) y := by
  intro i hi
  change i < 3 at hi
  interval_cases i
  · intro j hj
    have hj4 : j < 4 := by
      simpa [RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch] using hj
    have hh := hD0 j hj4
    interval_cases j <;>
      simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch, LowParameters.scalar] using hh
  · intro j hj
    have hj4 : j < 4 := by
      simpa [RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch] using hj
    have hh := hD1 j hj4
    interval_cases j <;>
      simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch, LowParameters.scalar] using hh
  · intro j hj
    fin_cases b <;> cases hkind : P.kind
    all_goals
      simp [RowSignature.branch, RowSignature.column, lowChoose, LowParameters.expectedSignature,
        LowParameters.tBranch, LowParameters.endpoints, hkind] at hj
    all_goals
      have hh := hT j hj
      interval_cases j <;>
        simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
          LowParameters.expectedSignature, LowParameters.tBranch, LowParameters.scalar,
          LowParameters.endpoints, hkind] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The paid literal row supports the actual original-domain arguments at either endpoint. -/
theorem _root_.solution {P : LowParameters} {knot : ℕ}
    {R : HlawkaSchatten.AboveExponent.Checks.Support.Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (b : Fin 2)
    (y : ℕ → ℕ → ℝ)
    (hD0 : ∀ j, j < 4 → 0 ≤ y 0 j ∧ y 0 j ≤ (if j = 0 then 2 else 1))
    (hD1 : ∀ j, j < 4 → 0 ≤ y 1 j ∧ y 1 j ≤ (if j = 0 then 2 else 1))
    (hT : ∀ j, j < 3 → (P.endpoints b : ℝ) ≤ y 2 j ∧ y 2 j ≤ 1) :
    (P.expectedSignature knot).value (lowChoose b) y < ((P.expectedSignature knot).target : ℝ) :=
  LowParameters.checked_support_from_signature hbind hcheck (lowChoose b)
    (P.low_choice_valid knot b) y (P.low_argument_domains knot b y hD0 hD1 hT)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
