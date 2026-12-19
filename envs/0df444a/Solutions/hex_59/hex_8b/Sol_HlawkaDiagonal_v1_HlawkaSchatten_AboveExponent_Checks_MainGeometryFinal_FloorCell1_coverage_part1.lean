-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:39:38.299107+00:00
-- url     : https://prove2.me/submissions/eb1a4243-5c24-420a-a42e-8d2f370fb19f

import Definitions.hex_2c.hex_8d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell1Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ))
    (hq2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ))
    (hq3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1333 / 450 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (42703 / 11250 : ℝ), (-259 / 90 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2072 / 1125 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-41 / 100 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (-797 / 1250 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ))
    (hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ))
    (hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-45 : ℝ) * a + (-50 : ℝ) * b + (239 / 5 : ℝ), (156295 / 3724 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-210536 / 4655 : ℝ), (-5995 / 1862 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (11302 / 4655 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ))
    (hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ))
    (hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-1991 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (163433 / 30000 : ℝ), (643 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-13503 / 2000 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (319 / 100 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-22097 / 7500 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ))
    (hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ))
    (hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (65 / 22 : ℝ) * a + (-50 / 11 : ℝ) * b + (-83 / 110 : ℝ), (16235 / 10868 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-356561 / 163020 : ℝ), (445 / 247 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-4847 / 3705 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ))
    (hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (194550 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2041 / 1813 : ℝ), (-5 : ℝ) * a + (-101450 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (38968 / 9065 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (5 : ℝ) * a + (150 / 37 : ℝ) * b + (-877 / 185 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ))
    (hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ))
    (hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-5 : ℝ) * a + (150 / 37 : ℝ) * b + (492 / 185 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (245 / 39 : ℝ) * a + (5950 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-30608 / 7215 : ℝ), (-50 / 39 : ℝ) * a + (18750 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (22 / 1443 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ))
    (hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10805 / 1486 : ℝ) * b + (3375 / 1486 : ℝ) * m + (19 / 10 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (-5 : ℝ) * a + (8305 / 1486 : ℝ) * b + (-875 / 1486 : ℝ) * m + (23 / 10 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (5 : ℝ) * a + (-1875 / 743 : ℝ) * b + (1875 / 743 : ℝ) * m + (-16 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-1875 / 743 : ℝ) * b + (1875 / 743 : ℝ) * m + (21 / 5 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (10 / 3 : ℝ) * a + (-5180 / 2229 : ℝ) * b + (-750 / 743 : ℝ) * m + (-23 / 15 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (5 / 3 : ℝ) * a + (1430 / 2229 : ℝ) * b + (2000 / 743 : ℝ) * m + (-5 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1
set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ))
    (hs2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ)
  ·
    have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
    have hq1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ) := by linarith
    have hq2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ) := by linarith
    have hq3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ)
    ·
      by_cases hs6 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ) := by linarith
        have hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ) := by linarith
        have hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs8 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
        ·
          by_cases hs9 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
            have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                ·
                  by_cases hs15 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                    have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs17 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs19 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs22 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                  ·
                    by_cases hs23 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs25 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
              have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs30 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
          ·
            by_cases hs31 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                  have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                  ·
                    by_cases hs37 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs39 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs42 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
              have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs46 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
              have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs48 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs50 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs53 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
        have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
        have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs55 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
        ·
          by_cases hs56 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
            have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
            have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs58 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
            ·
              by_cases hs59 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs61 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs63 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1
