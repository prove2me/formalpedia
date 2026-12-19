-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1.tetra12
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:26:42.089437+00:00
-- url     : https://prove2.me/submissions/770cfa61-0e75-426c-a688-7e69c0704a8e

import Definitions.hex_bf.hex_8c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell1Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ))
    (hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ))
    (hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ))
    (hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(243295 / 70267 : ℝ) * a + (-640250 / 70267 : ℝ) * b + (-459375 / 70267 : ℝ) * m + (399666 / 351335 : ℝ), (-559005 / 70267 : ℝ) * a + (546500 / 70267 : ℝ) * b + (495000 / 70267 : ℝ) * m + (897816 / 351335 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (398835 / 70267 : ℝ) * a + (-125000 / 70267 : ℝ) * b + (47500 / 70267 : ℝ) * m + (-1361772 / 351335 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
