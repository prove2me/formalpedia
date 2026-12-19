-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.tetra15
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:02:36.078868+00:00
-- url     : https://prove2.me/submissions/60e050df-07c9-4fb9-8447-bd915ddea05e

import Definitions.hex_b7.hex_71.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell15Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ))
    (hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ))
    (hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ))
    (hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-102925 / 17853 : ℝ) * a + (-156250 / 17853 : ℝ) * b + (59375 / 17853 : ℝ) * m + (46120 / 17853 : ℝ), (1573150 / 232089 : ℝ) * a + (1412500 / 232089 : ℝ) * b + (-1429400 / 232089 : ℝ) * m + (-191977 / 232089 : ℝ), (21850 / 21099 : ℝ) * a + (-57500 / 21099 : ℝ) * b + (103000 / 21099 : ℝ) * m + (-59179 / 21099 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
