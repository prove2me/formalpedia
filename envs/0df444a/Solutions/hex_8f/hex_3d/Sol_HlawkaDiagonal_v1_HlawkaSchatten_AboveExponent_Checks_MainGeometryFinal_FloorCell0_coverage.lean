-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:48:56.100541+00:00
-- url     : https://prove2.me/submissions/d55aeaef-d451-4707-a2c2-1af52803ad9d

import Definitions.hex_7f.hex_11.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell0Final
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
import Theorems.hex_e0.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell0_coverage_part1
import Theorems.hex_ee.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell0_coverage_part2
import Theorems.hex_33.hex_36.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell0_coverage_part3
import Theorems.hex_23.hex_f1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell0_coverage_part4
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
theorem _root_.solution (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ)
  · by_cases hs2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ)
    · exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage_part1) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2
    · exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage_part2) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2
  · by_cases hs103 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ)
    · exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage_part3) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs103
    · exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage_part4) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs103
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
