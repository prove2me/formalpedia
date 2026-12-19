-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.support_quadratic_coefficient_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:27:44.665767+00:00
-- url     : https://prove2.me/submissions/f76d1c53-c6b2-40a2-a16a-489cf838f0cb

import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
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
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- The original quadratic coefficient is nonnegative at both checked i endpoints. -/
theorem _root_.solution (row : Fin 6) (side : Bool) :
    0 ≤ (1 - supportSideI row side / ((parameterAt row).h * (parameterAt row).U)) *
      ((parameterAt row).k - supportSideI row side) := by
  let P := parameterAt row
  let i := supportSideI row side
  let Q := P.h * P.U
  have hP := support_parameter_domain row
  have hk : 0 < P.k := hP.2.2.1.trans hP.2.2.2.1
  have hQ : 0 < Q := hk.trans hP.2.2.2.2.2.2.1
  have hi : 0 ≤ i ∧ i ≤ P.k := by
    cases side
    · exact ⟨le_rfl, hk.le⟩
    · exact ⟨hP.2.2.1.le, hP.2.2.2.1.le⟩
  have hiQ : i ≤ Q := hi.2.trans hP.2.2.2.2.2.2.1.le
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one hQ).mpr hiQ)) (sub_nonneg.mpr hi.2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
