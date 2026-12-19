-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11.tetra14
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:48:57.738687+00:00
-- url     : https://prove2.me/submissions/c0f72504-dc49-4ca9-bfb6-fa6c07f42e59

import Definitions.hex_55.hex_82.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell11Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ))
    (hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ))
    (hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ))
    (hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(64767 / 58174 : ℝ) * a + (-151549 / 29087 : ℝ) * b + (-51450 / 29087 : ℝ) * m + (150819 / 58174 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-80230 / 29087 : ℝ) * a + (176420 / 29087 : ℝ) * b + (-14000 / 29087 : ℝ) * m + (-27563 / 29087 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (10949 / 3422 : ℝ) * a + (1197 / 1711 : ℝ) * b + (-3150 / 1711 : ℝ) * m + (-7527 / 3422 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
