-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:52:49.92727+00:00
-- url     : https://prove2.me/submissions/e803a5e8-dd92-4b91-9729-5e7e4b0f9fb3

import Definitions.hex_18.hex_a0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell12Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ))
    (hq2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ))
    (hq3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (100 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-25200 / 40811 : ℝ), (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (25200 / 40811 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (50 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-113 / 37 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ))
    (hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ))
    (hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ))
    (hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (150 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-1503 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (27 / 8 : ℝ), (1503 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1503 / 296 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ))
    (hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-12525 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (264889 / 133644 : ℝ), (-100 / 37 : ℝ) * a + (12525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (2603 / 3612 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (100 / 37 : ℝ) * a + (-150 / 37 : ℝ) * b + (63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ))
    (hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (263 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (180600 / 40811 : ℝ) * a + (1900 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-139789 / 40811 : ℝ), (-1900 / 1103 : ℝ) * a + (-180600 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (139789 / 40811 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ))
    (hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (-100 / 37 : ℝ) * a + (5000 / 3309 : ℝ) * m + (245800 / 122433 : ℝ), (-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 3309 : ℝ) * m + (-2300 / 3309 : ℝ), (-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (100 / 37 : ℝ) * b + (5000 / 3309 : ℝ) * m + (-293567 / 122433 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ))
    (hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ))
    (hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-150 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (100 / 37 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-2909 / 296 : ℝ) * a + (2909 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ), (2909 / 296 : ℝ) * a + (-57 / 8 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ))
    (hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ))
    (hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 903 : ℝ) * a + (-2425 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ), (-72725 / 33411 : ℝ) * a + (2425 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-50 / 37 : ℝ) * a + (150 / 37 : ℝ) * b + (-63 / 37 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ))
    (hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ))
    (hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ))
    (hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-260600 / 122433 : ℝ) * a + (1900 / 3309 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (260600 / 122433 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ), (401200 / 122433 : ℝ) * a + (-260600 / 122433 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (-1900 / 3309 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ), (1900 / 3309 : ℝ) * a + (401200 / 122433 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (-278767 / 122433 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (63 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ)
      ·
        have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
          ·
            have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by first | assumption | linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs20 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs23 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs25 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs28 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ)
      ·
        by_cases hs29 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs31 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs33 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs35 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ)
              ·
                by_cases hs36 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs38 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs41 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs44 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs46 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs48 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
            ·
              by_cases hs49 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ)
              ·
                have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs51 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ)
                ·
                  by_cases hs52 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs54 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs58 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
              ·
                have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs60 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs63 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ)
    ·
      by_cases hs64 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
      ·
        by_cases hs65 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ)
        ·
          have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs67 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ)
          ·
            by_cases hs68 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
        ·
          by_cases hs73 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs76 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs78 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
            ·
              by_cases hs79 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs81 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs85 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
      ·
        by_cases hs86 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ)
        ·
          have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs88 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs91 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
        ·
          have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs93 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs95 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs97 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
              ·
                have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12
