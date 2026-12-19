-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.tetra17
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:17:41.593205+00:00
-- url     : https://prove2.me/submissions/eeeb476c-7417-4ded-87e0-fc77b48b5687

import Definitions.hex_0f.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell9DataSplitV1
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-1250 / 403 : ℝ) * a + (62500 / 7657 : ℝ) * b + (-1250 / 403 : ℝ) * m + (1250 / 403 : ℝ))
    (hq1 : 0 ≤ (679375 / 478361 : ℝ) * a + (-14826250 / 9088859 : ℝ) * b + (1686875 / 478361 : ℝ) * m + (-840575 / 478361 : ℝ))
    (hq2 : 0 ≤ (-2225 / 806 : ℝ) * a + (-140625 / 15314 : ℝ) * b + (5625 / 1612 : ℝ) * m + (2225 / 806 : ℝ))
    (hq3 : 0 ≤ (4249825 / 956722 : ℝ) * a + (48199375 / 18177718 : ℝ) * b + (-7489375 / 1913444 : ℝ) * m + (-2970703 / 956722 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-3650 / 1209 : ℝ) * a + (-390625 / 45942 : ℝ) * b + (15625 / 4836 : ℝ) * m + (3650 / 1209 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (6003800 / 1435083 : ℝ) * a + (181691875 / 54533154 : ℝ) * b + (-23951875 / 5740332 : ℝ) * m + (-4085117 / 1435083 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (3334375 / 2870166 : ℝ) * a + (-25931875 / 27266577 : ℝ) * b + (9379375 / 2870166 : ℝ) * m + (-4301575 / 2870166 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ), (-625 / 2418 : ℝ) * a + (15625 / 22971 : ℝ) * b + (-625 / 2418 : ℝ) * m + (625 / 2418 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
