-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7.tetra10
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:10:04.55075+00:00
-- url     : https://prove2.me/submissions/eda4f212-39c8-406d-9805-87ba1e0dfb0f

import Definitions.hex_21.hex_bc.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell7Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ))
    (hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ))
    (hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ))
    (hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2775 / 596 : ℝ) * a + (475 / 298 : ℝ) * b + (-625 / 149 : ℝ) * m + (2775 / 596 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (79175 / 12516 : ℝ) * a + (-3125 / 894 : ℝ) * b + (-625 / 3129 : ℝ) * m + (-4925 / 1788 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (6175 / 6258 : ℝ) * a + (4075 / 894 : ℝ) * b + (-8125 / 3129 : ℝ) * m + (-3181 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
