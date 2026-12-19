-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:46:20.057793+00:00
-- url     : https://prove2.me/submissions/52cd9208-5859-469a-85f5-d043a63b9e58

import Definitions.hex_40.hex_c4.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell6Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq2 : 0 ≤ (-125 / 68 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 323 : ℝ) * m + (209 / 68 : ℝ))
    (hq3 : 0 ≤ (-75 / 17 : ℝ) * a + (-1250 / 323 : ℝ) * m + (88 / 17 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-775 / 272 : ℝ) * a + (-1250 / 323 : ℝ) * m + (1051 / 272 : ℝ), (-75 / 272 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 323 : ℝ) * m + (479 / 272 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (31 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-100 / 11 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (8 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    (hq3 : 0 ≤ (125 / 44 : ℝ) * a + (425 / 66 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-19 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (111 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (775 / 176 : ℝ) * a + (425 / 66 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-97 / 16 : ℝ), (-1325 / 176 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (107 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq2 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ))
    (hq3 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (875 / 208 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-475 / 208 : ℝ), (-225 / 208 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (449 / 208 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (-107 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    (hq3 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (-27 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-275 / 112 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (51 / 112 : ℝ), (625 / 112 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-625 / 112 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ))
    (hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-775 / 408 : ℝ) * b + (-1250 / 323 : ℝ) * m + (81 / 34 : ℝ), (-25 / 4 : ℝ) * a + (-25 / 136 : ℝ) * b + (1250 / 323 : ℝ) * m + (331 / 68 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-15 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ))
    (hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    (hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (31 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (425 / 52 : ℝ) * a + (275 / 104 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-391 / 52 : ℝ), (-25 / 13 : ℝ) * a + (-1475 / 312 : ℝ) * b + (1250 / 247 : ℝ) * m + (85 / 26 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ))
    (hq3 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (925 / 264 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 / 4 : ℝ), (-25 / 4 : ℝ) * a + (-125 / 88 : ℝ) * b + (1250 / 209 : ℝ) * m + (5 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (-15 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ))
    (hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-11 / 7 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq3 : 0 ≤ (275 / 28 : ℝ) * a + (25 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-187 / 28 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (275 / 28 : ℝ) * a + (-25 / 56 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-83 / 14 : ℝ), (-25 / 7 : ℝ) * a + (425 / 168 : ℝ) * b + (1250 / 133 : ℝ) * m + (-23 / 28 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 6 : ℝ) * b + (625 / 152 : ℝ) * m + (23 / 16 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-625 / 456 : ℝ) * m + (181 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (25 / 4 : ℝ) * a + (625 / 152 : ℝ) * m + (-109 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ))
    (hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (-49 / 12 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (25 / 6 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 4 : ℝ) * a + (625 / 152 : ℝ) * m + (75 / 16 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-625 / 456 : ℝ) * m + (-131 / 48 : ℝ), (-625 / 456 : ℝ) * m + (25 / 48 : ℝ), (25 / 6 : ℝ) * b + (625 / 152 : ℝ) * m + (-57 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ))
    (hq1 : 0 ≤ (-25 / 6 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (25 / 6 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq3 : 0 ≤ (25 / 12 : ℝ) * a + (-25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (11 / 12 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-75 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-625 / 152 : ℝ) * m + (75 / 16 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (25 / 16 : ℝ) * a + (-125 / 48 : ℝ) * b + (-625 / 152 : ℝ) * m + (23 / 16 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (275 / 48 : ℝ) * a + (175 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (-371 / 48 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ))
    (hq1 : 0 ≤ (25 / 12 : ℝ) * a + (25 / 4 : ℝ) * b + (-625 / 114 : ℝ) * m + (-49 / 12 : ℝ))
    (hq2 : 0 ≤ (25 / 3 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (-22 / 3 : ℝ))
    (hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-325 / 48 : ℝ) * a + (-75 / 16 : ℝ) * b + (625 / 456 : ℝ) * m + (421 / 48 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (25 / 16 : ℝ) * a + (275 / 48 : ℝ) * b + (-625 / 152 : ℝ) * m + (-57 / 16 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (125 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-625 / 152 : ℝ) * m + (-109 / 16 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ), (-25 / 48 : ℝ) * a + (-25 / 48 : ℝ) * b + (625 / 456 : ℝ) * m + (25 / 48 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (12 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-125 / 68 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 323 : ℝ) * m + (209 / 68 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-75 / 17 : ℝ) * a + (-1250 / 323 : ℝ) * m + (88 / 17 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-125 / 68 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 323 : ℝ) * m + (209 / 68 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-75 / 17 : ℝ) * a + (-1250 / 323 : ℝ) * m + (88 / 17 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-100 / 11 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (8 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-100 / 11 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (8 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (125 / 44 : ℝ) * a + (425 / 66 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-19 / 4 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs18 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs21 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs23 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs25 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs28 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
        ·
          by_cases hs29 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-11 / 7 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (25 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-187 / 28 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ)
                    ·
                      by_cases hs39 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-11 / 7 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (25 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-187 / 28 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-25 / 6 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 12 : ℝ) * a + (-25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 66 : ℝ) * b + (1250 / 209 : ℝ) * m + (17 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-1 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-25 / 7 : ℝ) * a + (25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-11 / 7 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-11 / 7 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (25 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-187 / 28 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-25 / 6 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (25 / 12 : ℝ) * a + (-25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 12 : ℝ) * a + (25 / 4 : ℝ) * b + (-625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (25 / 3 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs53 : 0 ≤ (-100 / 11 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (8 : ℝ)
    ·
      by_cases hs54 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (125 / 44 : ℝ) * a + (425 / 66 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-19 / 4 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-100 / 11 : ℝ) * a + (-25 / 11 : ℝ) * b + (1250 / 209 : ℝ) * m + (8 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (125 / 44 : ℝ) * a + (425 / 66 : ℝ) * b + (-1250 / 209 : ℝ) * m + (-19 / 4 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 52 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 247 : ℝ) * m + (31 / 52 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (75 / 13 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-50 / 13 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 28 : ℝ) * a + (325 / 42 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-31 / 28 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-25 / 6 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 12 : ℝ) * a + (-25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (11 / 12 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (50 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-50 / 7 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 102 : ℝ) * b + (1250 / 323 : ℝ) * m + (365 / 68 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-50 / 17 : ℝ) * b + (-1250 / 323 : ℝ) * m + (49 / 17 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs87 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-75 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (49 / 13 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (125 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-365 / 52 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-25 / 6 : ℝ) * a + (-25 / 6 : ℝ) * b + (625 / 57 : ℝ) * m + (25 / 6 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 12 : ℝ) * a + (25 / 4 : ℝ) * b + (-625 / 114 : ℝ) * m + (-49 / 12 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (25 / 3 : ℝ) * a + (25 / 12 : ℝ) * b + (-625 / 114 : ℝ) * m + (-22 / 3 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell6
