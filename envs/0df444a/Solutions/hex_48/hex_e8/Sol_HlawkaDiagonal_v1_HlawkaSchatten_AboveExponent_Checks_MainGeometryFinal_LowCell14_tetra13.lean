-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.tetra13
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:56:14.807921+00:00
-- url     : https://prove2.me/submissions/35e29f13-ddf4-4798-bf3b-ba532f933255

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
    (hq0 : 0 ≤ (-9500 / 2389 : ℝ) * a + (25000 / 2389 : ℝ) * b + (-9500 / 2389 : ℝ) * m + (9500 / 2389 : ℝ))
    (hq1 : 0 ≤ (559590 / 117061 : ℝ) * a + (-388125 / 117061 : ℝ) * b + (260965 / 117061 : ℝ) * m + (-308745 / 117061 : ℝ))
    (hq2 : 0 ≤ (-513040 / 117061 : ℝ) * a + (265625 / 117061 : ℝ) * b + (2068865 / 468244 : ℝ) * m + (-1409501 / 468244 : ℝ))
    (hq3 : 0 ≤ (8550 / 2389 : ℝ) * a + (-22500 / 2389 : ℝ) * b + (-25525 / 9556 : ℝ) * m + (25525 / 9556 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (-559590 / 117061 : ℝ) * a + (388125 / 117061 : ℝ) * b + (1882665 / 468244 : ℝ) * m + (-1223301 / 468244 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (7600 / 2389 : ℝ) * a + (-20000 / 2389 : ℝ) * b + (-29325 / 9556 : ℝ) * m + (29325 / 9556 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (513040 / 117061 : ℝ) * a + (-265625 / 117061 : ℝ) * b + (214415 / 117061 : ℝ) * m + (-262195 / 117061 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ), (-950 / 2389 : ℝ) * a + (2500 / 2389 : ℝ) * b + (-950 / 2389 : ℝ) * m + (950 / 2389 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
