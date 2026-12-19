-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4.coverage_part4
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:39:52.482234+00:00
-- url     : https://prove2.me/submissions/318323a5-e993-4a64-ab10-18022714bbf9

import Definitions.hex_7b.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell4Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ))
    (hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ))
    (hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-3171 / 496 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (3915 / 496 : ℝ), (5589 / 496 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-5589 / 496 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (47 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-55 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ))
    (hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ))
    (hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (8625 / 1712 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-5313 / 1712 : ℝ), (230425 / 159216 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-379225 / 159216 : ℝ), (1975 / 1488 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1975 / 1488 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ))
    (hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (975425 / 118424 : ℝ) * b + (-625 / 131 : ℝ) * m + (-49251 / 59212 : ℝ), (-25 / 4 : ℝ) * a + (-523475 / 118424 : ℝ) * b + (625 / 131 : ℝ) * m + (91273 / 14803 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (25 / 4 : ℝ) * a + (5175 / 904 : ℝ) * b + (-1497 / 226 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ))
    (hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ))
    (hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-25 / 4 : ℝ) * a + (5175 / 904 : ℝ) * b + (551 / 113 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (3275 / 372 : ℝ) * a + (137075 / 84072 : ℝ) * b + (-625 / 93 : ℝ) * m + (-79681 / 10509 : ℝ), (-475 / 186 : ℝ) * a + (183775 / 84072 : ℝ) * b + (625 / 93 : ℝ) * m + (59533 / 42036 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ))
    (hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-257225 / 25456 : ℝ) * b + (98125 / 25456 : ℝ) * m + (3 / 2 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (-25 / 4 : ℝ) * a + (170975 / 25456 : ℝ) * b + (-11875 / 25456 : ℝ) * m + (19 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-129375 / 25456 : ℝ) * b + (129375 / 25456 : ℝ) * m + (-21 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-129375 / 25456 : ℝ) * b + (129375 / 25456 : ℝ) * m + (25 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-84725 / 25456 : ℝ) * b + (-74375 / 25456 : ℝ) * m + (-19 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (-1525 / 25456 : ℝ) * b + (160625 / 25456 : ℝ) * m + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ))
    (hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-218675 / 39744 : ℝ) * b + (278125 / 39744 : ℝ) * m + (60911 / 9936 : ℝ), (132425 / 39744 : ℝ) * b + (-364375 / 39744 : ℝ) * m + (4639 / 9936 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (25 / 4 : ℝ) * a + (-625 / 192 : ℝ) * b + (-625 / 192 : ℝ) * m + (-227 / 48 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ))
    (hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ))
    (hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (-25 / 4 : ℝ) * a + (-625 / 192 : ℝ) * b + (-625 / 192 : ℝ) * m + (325 / 48 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (-475 / 62 : ℝ) * a + (-319925 / 17856 : ℝ) * b + (176875 / 17856 : ℝ) * m + (41525 / 4464 : ℝ), (1725 / 124 : ℝ) * a + (93725 / 5952 : ℝ) * b + (-71875 / 5952 : ℝ) * m + (-21137 / 1488 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ))
    (hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ))
    (hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ))
    (hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-875 / 216 : ℝ) * a + (475 / 216 : ℝ) * b + (-625 / 108 : ℝ) * m + (875 / 216 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (104075 / 23112 : ℝ) * a + (-175375 / 23112 : ℝ) * b + (-14375 / 11556 : ℝ) * m + (-59363 / 23112 : ℝ), (222775 / 69336 : ℝ) * a + (627775 / 69336 : ℝ) * b + (-90625 / 34668 : ℝ) * m + (-287575 / 69336 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ))
    (hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ))
    (hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ))
    (hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (181925 / 44712 : ℝ) * a + (-376975 / 44712 : ℝ) * b + (-239375 / 22356 : ℝ) * m + (-47789 / 44712 : ℝ), (-395825 / 44712 : ℝ) * a + (442525 / 44712 : ℝ) * b + (153125 / 22356 : ℝ) * m + (261689 / 44712 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (1825 / 216 : ℝ) * a + (475 / 216 : ℝ) * b + (-625 / 108 : ℝ) * m + (-1609 / 216 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4
set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (82 / 25 : ℝ)))
    (hs125 : ¬ (0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs155 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
  ·
    by_cases hs156 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ)
    ·
      by_cases hs157 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
      ·
        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
        have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
        have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs160 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
      ·
        by_cases hs161 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
          have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
          have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs164 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
        ·
          have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
          have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs166 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
          ·
            have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs168 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
            ·
              have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
              have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
              have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs170 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
              ·
                have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs172 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                  have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs174 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                    have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs176 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                      have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                      have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                      have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs179 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
    ·
      by_cases hs180 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
      ·
        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
        have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
        have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs182 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
        ·
          have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
          have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs184 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
          ·
            have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs186 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
            ·
              have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
              have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs188 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
              ·
                have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs190 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                  have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                  have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs193 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
      ·
        by_cases hs194 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
        ·
          have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
          have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs196 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
          ·
            have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs198 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
            ·
              by_cases hs199 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs201 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs203 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                    have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs205 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                      have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                      have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                      have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs208 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
              ·
                have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs210 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                  have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs212 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                    have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs214 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                      have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                      have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                      have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs217 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
        ·
          have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs219 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
          ·
            by_cases hs220 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
            ·
              have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
              have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs222 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
              ·
                have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs224 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                  have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs226 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                    have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                    have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs229 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
            ·
              have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs231 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
              ·
                have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs233 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                ·
                  have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                  have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs235 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                    have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                    have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4
