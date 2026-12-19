-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.tetra10
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:55:55.714892+00:00
-- url     : https://prove2.me/submissions/91aff406-fb7e-42aa-a245-21ebbcfbfbd8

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
    (hq1 : 0 ≤ (-42500 / 8841 : ℝ) * a + (-42500 / 8841 : ℝ) * b + (31175 / 8841 : ℝ) * m + (-10546 / 8841 : ℝ))
    (hq2 : 0 ≤ (2680900 / 1423401 : ℝ) * a + (-7486250 / 1423401 : ℝ) * b + (-2402675 / 1423401 : ℝ) * m + (2402675 / 1423401 : ℝ))
    (hq3 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-38750 / 8841 : ℝ) * a + (-38750 / 8841 : ℝ) * b + (34925 / 8841 : ℝ) * m + (-14296 / 8841 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (-424050 / 474467 : ℝ) * a + (2965000 / 474467 : ℝ) * b + (-8050250 / 1423401 : ℝ) * m + (2050794 / 474467 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (3284650 / 1423401 : ℝ) * a + (-6882500 / 1423401 : ℝ) * b + (-1798925 / 1423401 : ℝ) * m + (1798925 / 1423401 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ), (1250 / 2947 : ℝ) * a + (1250 / 2947 : ℝ) * b + (1250 / 2947 : ℝ) * m + (-1250 / 2947 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
