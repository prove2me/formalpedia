-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8.tetra11
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:12:37.646535+00:00
-- url     : https://prove2.me/submissions/eaf71384-1be1-44a4-8188-5536d0b7380b

import Definitions.hex_4e.hex_5d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell8Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-380000 / 351117 : ℝ) * a + (-380000 / 351117 : ℝ) * b + (1000000 / 351117 : ℝ) * m + (380000 / 351117 : ℝ))
    (hq1 : 0 ≤ (482500 / 117039 : ℝ) * a + (482500 / 117039 : ℝ) * b + (270250 / 117039 : ℝ) * m + (-482500 / 117039 : ℝ))
    (hq2 : 0 ≤ (2210920 / 351117 : ℝ) * a + (-1300250 / 351117 : ℝ) * b + (-1198250 / 351117 : ℝ) * m + (-455335 / 351117 : ℝ))
    (hq3 : 0 ≤ (-3278420 / 351117 : ℝ) * a + (232750 / 351117 : ℝ) * b + (-612500 / 351117 : ℝ) * m + (1873952 / 351117 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-85280 / 9003 : ℝ) * a + (4750 / 9003 : ℝ) * b + (-12500 / 9003 : ℝ) * m + (49268 / 9003 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (240380 / 39013 : ℝ) * a + (-149750 / 39013 : ℝ) * b + (-119250 / 39013 : ℝ) * m + (-45315 / 39013 : ℝ), (1400000 / 351117 : ℝ) * a + (1400000 / 351117 : ℝ) * b + (935750 / 351117 : ℝ) * m + (-1400000 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
