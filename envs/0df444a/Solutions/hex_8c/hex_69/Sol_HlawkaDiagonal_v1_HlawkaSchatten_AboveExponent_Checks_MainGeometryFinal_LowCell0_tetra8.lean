-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0.tetra8
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:36:30.767412+00:00
-- url     : https://prove2.me/submissions/f76ea353-1503-48d6-9f6c-9b3d919ae76f

import Definitions.hex_28.hex_a8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell0V4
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ))
    (hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ))
    (hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ))
    (hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-376100 / 116957 : ℝ) * a + (-60000 / 116957 : ℝ) * b + (-60000 / 116957 : ℝ) * m + (262304 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (98650 / 116957 : ℝ) * a + (-2747300 / 1052613 : ℝ) * b + (19625 / 116957 : ℝ) * m + (46756 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (-185050 / 116957 : ℝ) * a + (-875200 / 1052613 : ℝ) * b + (-422125 / 116957 : ℝ) * m + (270397 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0
