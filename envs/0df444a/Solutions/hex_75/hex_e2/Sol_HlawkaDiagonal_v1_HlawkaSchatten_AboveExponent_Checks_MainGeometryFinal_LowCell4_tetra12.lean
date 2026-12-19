-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4.tetra12
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:33:38.739749+00:00
-- url     : https://prove2.me/submissions/9ae52f6f-b03c-439b-a0bb-1b9361d8c1f6

import Definitions.hex_a0.hex_d6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell4Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-118750 / 31431 : ℝ) * a + (312500 / 31431 : ℝ) * b + (-118750 / 31431 : ℝ) * m + (118750 / 31431 : ℝ))
    (hq1 : 0 ≤ (1023275 / 125724 : ℝ) * a + (-156250 / 31431 : ℝ) * b + (59375 / 31431 : ℝ) * m + (-897551 / 125724 : ℝ))
    (hq2 : 0 ≤ (-915355 / 125724 : ℝ) * a + (85250 / 31431 : ℝ) * b + (24125 / 10477 : ℝ) * m + (1204297 / 209540 : ℝ))
    (hq3 : 0 ≤ (30590 / 10477 : ℝ) * a + (-80500 / 10477 : ℝ) * b + (-13000 / 31431 : ℝ) * m + (-217879 / 157155 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(79895 / 31431 : ℝ) * a + (-210250 / 31431 : ℝ) * b + (-24875 / 31431 : ℝ) * m + (-158504 / 157155 : ℝ), (-962855 / 125724 : ℝ) * a + (116500 / 31431 : ℝ) * b + (60500 / 31431 : ℝ) * m + (3850391 / 628620 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (975775 / 125724 : ℝ) * a + (-125000 / 31431 : ℝ) * b + (47500 / 31431 : ℝ) * m + (-850051 / 125724 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ), (-11875 / 31431 : ℝ) * a + (31250 / 31431 : ℝ) * b + (-11875 / 31431 : ℝ) * m + (11875 / 31431 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4
