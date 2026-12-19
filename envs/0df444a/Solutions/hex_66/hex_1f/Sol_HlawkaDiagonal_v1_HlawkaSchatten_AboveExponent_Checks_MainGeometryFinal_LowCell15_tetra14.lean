-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.tetra14
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:01:43.665773+00:00
-- url     : https://prove2.me/submissions/cdab8678-6f7e-447e-9a19-b490ca347790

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
    (hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ))
    (hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ))
    (hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1764100 / 420357 : ℝ) * a + (-130000 / 60051 : ℝ) * b + (1238450 / 420357 : ℝ) * m + (382927 / 420357 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (1306300 / 420357 : ℝ) * a + (-125000 / 60051 : ℝ) * b + (-1696250 / 420357 : ℝ) * m + (495230 / 420357 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (188425 / 60051 : ℝ) * a + (-68750 / 60051 : ℝ) * b + (188425 / 60051 : ℝ) * m + (-188425 / 60051 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
