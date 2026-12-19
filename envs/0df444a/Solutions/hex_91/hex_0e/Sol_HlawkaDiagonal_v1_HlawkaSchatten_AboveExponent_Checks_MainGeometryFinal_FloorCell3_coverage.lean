-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:39:45.970044+00:00
-- url     : https://prove2.me/submissions/83fa9b06-7b02-4e98-85e0-e2086545e499

import Definitions.hex_7a.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell3Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ))
    (hq2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 247 : ℝ) * m + (23 / 130 : ℝ))
    (hq3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-569 / 130 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (5 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-148 / 65 : ℝ), (-5 : ℝ) * b + (1250 / 247 : ℝ) * m + (148 / 65 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (5 / 2 : ℝ) * a + (5 : ℝ) * b + (-53 / 10 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ))
    (hq1 : 0 ≤ (145 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-569 / 80 : ℝ))
    (hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ))
    (hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 8 : ℝ) * b + (-625 / 76 : ℝ) * m + (-23 / 80 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (15 / 2 : ℝ) * a + (-5 : ℝ) * b + (-21 / 10 : ℝ), (-5 / 2 : ℝ) * a + (21 / 10 : ℝ), (-105 / 16 : ℝ) * a + (65 / 8 : ℝ) * b + (-625 / 76 : ℝ) * m + (29 / 16 : ℝ), (105 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-401 / 80 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ))
    (hq3 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-35 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (293 / 90 : ℝ), (-5 : ℝ) * a + (35 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (17 / 18 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 : ℝ) * a + (-15 / 2 : ℝ) * b + (8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ))
    (hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ))
    (hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-5 / 2 : ℝ) * b + (29 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (90 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-333 / 65 : ℝ), (-25 / 13 : ℝ) * a + (-90 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (333 / 65 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ), (5 / 2 : ℝ) * b + (-8 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1250 / 741 : ℝ) * m + (25 / 39 : ℝ), (-5 : ℝ) * a + (1250 / 741 : ℝ) * m + (694 / 195 : ℝ), (-1250 / 741 : ℝ) * m + (25 / 39 : ℝ), (5 : ℝ) * a + (-5 : ℝ) * b + (1250 / 741 : ℝ) * m + (-25 / 39 : ℝ), (-1250 / 741 : ℝ) * m + (25 / 39 : ℝ), (5 : ℝ) * b + (1250 / 741 : ℝ) * m + (-749 / 195 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ))
    (hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ))
    (hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-35 / 12 : ℝ) * a + (35 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ), (-25 / 12 : ℝ) * a + (-35 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (-5 / 2 : ℝ) * a + (15 / 2 : ℝ) * b + (-16 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ))
    (hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ))
    (hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-15 / 2 : ℝ) * a + (5 / 2 : ℝ) * b + (21 / 5 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * b + (0 : ℝ), (205 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ), (-205 / 16 : ℝ) * a + (105 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ))
    (hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ))
    (hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ))
    (hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-170 / 39 : ℝ) * a + (25 / 39 : ℝ) * b + (-1250 / 741 : ℝ) * m + (694 / 195 : ℝ), (-25 / 39 : ℝ) * a + (-25 / 39 : ℝ) * b + (1250 / 741 : ℝ) * m + (25 / 39 : ℝ), (220 / 39 : ℝ) * a + (-170 / 39 : ℝ) * b + (-1250 / 741 : ℝ) * m + (-25 / 39 : ℝ), (-25 / 39 : ℝ) * a + (-25 / 39 : ℝ) * b + (1250 / 741 : ℝ) * m + (25 / 39 : ℝ), (25 / 39 : ℝ) * a + (220 / 39 : ℝ) * b + (-1250 / 741 : ℝ) * m + (-749 / 195 : ℝ), (-25 / 39 : ℝ) * a + (-25 / 39 : ℝ) * b + (1250 / 741 : ℝ) * m + (25 / 39 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (16 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 247 : ℝ) * m + (23 / 130 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-569 / 130 : ℝ)
      ·
        have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (5 : ℝ) * b + (-37 / 5 : ℝ) := by linarith
        have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (1250 / 247 : ℝ) * m + (23 / 130 : ℝ) := by linarith
        have hq3 : 0 ≤ (15 / 2 : ℝ) * a + (-1250 / 247 : ℝ) * m + (-569 / 130 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
          have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
          ·
            have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs16 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs19 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
              ·
                have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs22 : 0 ≤ (145 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-569 / 80 : ℝ)
      ·
        by_cases hs23 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (145 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-569 / 80 : ℝ) := by linarith
          have hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ) := by linarith
          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 8 : ℝ) * b + (-625 / 76 : ℝ) * m + (-23 / 80 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs25 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ) := by linarith
            have hq3 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs27 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs29 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ)
              ·
                by_cases hs30 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs32 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs36 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
          have hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
          have hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
          have hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs38 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
            have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs40 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ)
            ·
              by_cases hs41 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ)
              ·
                by_cases hs42 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
                ·
                  have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs44 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs47 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs49 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                  ·
                    have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                    have hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs52 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs54 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                ·
                  have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                  have hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs57 : 0 ≤ (145 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-569 / 80 : ℝ)
    ·
      by_cases hs58 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ)
      ·
        by_cases hs59 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 8 : ℝ) * b + (-625 / 76 : ℝ) * m + (-23 / 80 : ℝ)
        ·
          have hq0 : 0 ≤ (-15 : ℝ) * a + (63 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (145 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (-569 / 80 : ℝ) := by linarith
          have hq2 : 0 ≤ (10 : ℝ) * a + (-5 : ℝ) * b + (-21 / 5 : ℝ) := by linarith
          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 8 : ℝ) * b + (-625 / 76 : ℝ) * m + (-23 / 80 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs61 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ)
          ·
            by_cases hs62 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs66 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
        ·
          by_cases hs67 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ) := by linarith
            have hq3 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs70 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs72 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
            ·
              have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-10 : ℝ) * b + (16 / 5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (229 / 90 : ℝ) := by linarith
            have hq3 : 0 ≤ (-65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (437 / 90 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
            have hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
            have hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ)
        ·
          by_cases hs84 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ)
          ·
            have hq0 : 0 ≤ (15 : ℝ) * b + (-48 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (-245 / 26 : ℝ) * b + (1250 / 247 : ℝ) * m + (437 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-5 : ℝ) * b + (37 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (-15 / 26 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-229 / 65 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs86 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ)
            ·
              by_cases hs87 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
              ·
                have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs91 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ)
          ·
            by_cases hs92 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ)
            ·
              have hq0 : 0 ≤ (-2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-5 : ℝ) * b + (2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs94 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs97 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ)
            ·
              have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-5 : ℝ) * a + (10 : ℝ) * b + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-55 / 12 : ℝ) * a + (-5 / 12 : ℝ) * b + (625 / 171 : ℝ) * m + (253 / 90 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 12 : ℝ) * a + (65 / 12 : ℝ) * b + (-625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs99 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
              ·
                have hq0 : 0 ≤ (15 : ℝ) * a + (-15 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-245 / 16 : ℝ) * a + (145 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 : ℝ) * a + (5 : ℝ) * b + (21 / 5 : ℝ) := by linarith
                have hq3 : 0 ≤ (165 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (-253 / 40 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 247 : ℝ) * m + (50 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 39 : ℝ) * a + (245 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-874 / 195 : ℝ) := by linarith
                have hq2 : 0 ≤ (245 / 39 : ℝ) * a + (-145 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-50 / 39 : ℝ) := by linarith
                have hq3 : 0 ≤ (-145 / 39 : ℝ) * a + (50 / 39 : ℝ) * b + (-2500 / 741 : ℝ) * m + (569 / 195 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell3
