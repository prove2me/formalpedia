-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:30:45.174481+00:00
-- url     : https://prove2.me/submissions/aa207ce6-f366-4e48-a49b-73e33f0c5bb5

import Definitions.hex_fe.hex_3a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell3Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ))
    (hq2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 347 : ℝ) * m + (1537 / 3470 : ℝ))
    (hq3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-16111 / 3470 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (5 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-4412 / 1735 : ℝ), (-5 : ℝ) * b + (1250 / 347 : ℝ) * m + (4412 / 1735 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (5 / 2 : ℝ) * a + (5 : ℝ) * b + (-53 / 10 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ))
    (hq1 : 0 ≤ (4255 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-17111 / 2520 : ℝ))
    (hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ))
    (hq3 : 0 ≤ (-1735 / 504 : ℝ) * a + (1735 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-1537 / 2520 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (15 / 2 : ℝ) * a + (-5 : ℝ) * b + (-21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-2995 / 504 : ℝ) * a + (1735 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (751 / 504 : ℝ), (2995 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-11819 / 2520 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ))
    (hq3 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2995 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (451 / 130 : ℝ), (-5 : ℝ) * a + (2995 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (19 / 26 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 : ℝ) * a + (-15 / 2 : ℝ) * b + (8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ))
    (hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ))
    (hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-5 / 2 : ℝ) * b + (29 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (2210 / 347 : ℝ) * a + (475 / 347 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-7927 / 1735 : ℝ), (-475 / 347 : ℝ) * a + (-2210 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (7927 / 1735 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1250 / 1041 : ℝ) * m + (575 / 1041 : ℝ), (-5 : ℝ) * a + (1250 / 1041 : ℝ) * m + (18986 / 5205 : ℝ), (-1250 / 1041 : ℝ) * m + (575 / 1041 : ℝ), (5 : ℝ) * a + (-5 : ℝ) * b + (1250 / 1041 : ℝ) * m + (-575 / 1041 : ℝ), (-1250 / 1041 : ℝ) * m + (575 / 1041 : ℝ), (5 : ℝ) * b + (1250 / 1041 : ℝ) * m + (-19531 / 5205 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ))
    (hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ))
    (hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2995 / 884 : ℝ) * a + (2995 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ), (-1425 / 884 : ℝ) * a + (-2995 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (-5 / 2 : ℝ) * a + (15 / 2 : ℝ) * b + (-16 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ))
    (hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ))
    (hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-15 / 2 : ℝ) * a + (5 / 2 : ℝ) * b + (21 / 5 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (4895 / 504 : ℝ) * a + (-475 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ), (-4895 / 504 : ℝ) * a + (2995 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ))
    (hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ))
    (hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ))
    (hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4730 / 1041 : ℝ) * a + (475 / 1041 : ℝ) * b + (-1250 / 1041 : ℝ) * m + (19486 / 5205 : ℝ), (-475 / 1041 : ℝ) * a + (-475 / 1041 : ℝ) * b + (1250 / 1041 : ℝ) * m + (475 / 1041 : ℝ), (5680 / 1041 : ℝ) * a + (-4730 / 1041 : ℝ) * b + (-1250 / 1041 : ℝ) * m + (-475 / 1041 : ℝ), (-475 / 1041 : ℝ) * a + (-475 / 1041 : ℝ) * b + (1250 / 1041 : ℝ) * m + (475 / 1041 : ℝ), (475 / 1041 : ℝ) * a + (5680 / 1041 : ℝ) * b + (-1250 / 1041 : ℝ) * m + (-19031 / 5205 : ℝ), (-475 / 1041 : ℝ) * a + (-475 / 1041 : ℝ) * b + (1250 / 1041 : ℝ) * m + (475 / 1041 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (16 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 347 : ℝ) * m + (1537 / 3470 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-16111 / 3470 : ℝ)
      ·
        have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 347 : ℝ) * m + (1537 / 3470 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-16111 / 3470 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
          ·
            have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ) := by first | assumption | linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs16 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs19 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
              ·
                have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs22 : 0 ≤ (4255 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-17111 / 2520 : ℝ)
      ·
        by_cases hs23 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (4255 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-17111 / 2520 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-1735 / 504 : ℝ) * a + (1735 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-1537 / 2520 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs25 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs27 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs29 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ)
              ·
                by_cases hs30 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs32 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs36 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ) := by first | assumption | linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs38 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs40 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ)
            ·
              by_cases hs41 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ)
              ·
                by_cases hs42 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs44 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs47 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs49 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs52 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs54 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs57 : 0 ≤ (4255 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-17111 / 2520 : ℝ)
    ·
      by_cases hs58 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
      ·
        by_cases hs59 : 0 ≤ (-1735 / 504 : ℝ) * a + (1735 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-1537 / 2520 : ℝ)
        ·
          have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (4255 / 504 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (-17111 / 2520 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-1735 / 504 : ℝ) * a + (1735 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-1537 / 2520 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs61 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ)
          ·
            by_cases hs62 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs66 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
        ·
          by_cases hs67 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs70 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs72 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
            ·
              have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (303 / 130 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (659 / 130 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ) := by first | assumption | linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ)
        ·
          by_cases hs84 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-6155 / 694 : ℝ) * b + (1250 / 347 : ℝ) * m + (10703 / 1735 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (-785 / 694 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-5151 / 1735 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs86 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ)
            ·
              by_cases hs87 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
              ·
                have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs91 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ)
          ·
            by_cases hs92 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ)
            ·
              have hq0 : 0 ≤ (-2500 / 347 : ℝ) * m + (1150 / 347 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-22406 / 5205 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 1041 : ℝ) * m + (16111 / 5205 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 1041 : ℝ) * m + (-1150 / 1041 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs94 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs97 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-3635 / 884 : ℝ) * a + (-785 / 884 : ℝ) * b + (625 / 221 : ℝ) * m + (6407 / 2210 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5205 / 884 : ℝ) * a + (5205 / 884 : ℝ) * b + (-625 / 221 : ℝ) * m + (575 / 442 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs99 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-6155 / 504 : ℝ) * a + (4255 / 504 : ℝ) * b + (625 / 126 : ℝ) * m + (475 / 252 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (3635 / 504 : ℝ) * a + (785 / 504 : ℝ) * b + (-625 / 126 : ℝ) * m + (-6407 / 1260 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-950 / 347 : ℝ) * a + (-950 / 347 : ℝ) * b + (2500 / 347 : ℝ) * m + (950 / 347 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (950 / 1041 : ℝ) * a + (6155 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-21406 / 5205 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (6155 / 1041 : ℝ) * a + (-4255 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (-950 / 1041 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-4255 / 1041 : ℝ) * a + (950 / 1041 : ℝ) * b + (-2500 / 1041 : ℝ) * m + (17111 / 5205 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell3
