-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.tetra9
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:55:53.867786+00:00
-- url     : https://prove2.me/submissions/fb1f5c97-a937-4404-ba5c-d8faa0cdc1f0

import Definitions.hex_d2.hex_e5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell14Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ))
    (hq1 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ))
    (hq2 : 0 ≤ (156325 / 67781 : ℝ) * a + (-1381875 / 135562 : ℝ) * b + (2163500 / 203343 : ℝ) * m + (-563011 / 67781 : ℝ))
    (hq3 : 0 ≤ (5000 / 8841 : ℝ) * a + (5000 / 8841 : ℝ) * b + (-68675 / 8841 : ℝ) * m + (56887 / 8841 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1360225 / 203343 : ℝ) * a + (2363125 / 406686 : ℝ) * b + (-1360225 / 203343 : ℝ) * m + (1360225 / 203343 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (185075 / 67781 : ℝ) * a + (-1324375 / 135562 : ℝ) * b + (2249750 / 203343 : ℝ) * m + (-591761 / 67781 : ℝ), (1250 / 1263 : ℝ) * a + (1250 / 1263 : ℝ) * b + (-9275 / 1263 : ℝ) * m + (7591 / 1263 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
