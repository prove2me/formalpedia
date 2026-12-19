-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:08:39.315024+00:00
-- url     : https://prove2.me/submissions/f61a6272-00db-4aa2-b806-fdab4a01f430

import Definitions.hex_e7.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell16Final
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
import Theorems.hex_73.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra0
import Theorems.hex_e9.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra1
import Theorems.hex_9f.hex_4f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra2
import Theorems.hex_2a.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra3
import Theorems.hex_4e.hex_b0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra4
import Theorems.hex_eb.hex_f7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra5
import Theorems.hex_67.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra6
import Theorems.hex_a1.hex_75.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra7
import Theorems.hex_a1.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell16_tetra8
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ))
    (hs2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ)
  ·
    have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by first | assumption | linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
    ·
      have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by first | assumption | linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs7 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
      ·
        by_cases hs8 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
        ·
          by_cases hs9 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs13 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs17 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
        ·
          have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by first | assumption | linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs19 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
          ·
            have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ))
    (hs2 : ¬ (0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs22 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
  ·
    by_cases hs23 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
    ·
      have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-1007 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (5132 / 1715 : ℝ) := by first | assumption | linarith
      exact tetra1 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs26 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
    ·
      by_cases hs27 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
      ·
        have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs29 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
        ·
          by_cases hs30 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs33 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
          ·
            by_cases hs34 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs36 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs38 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs41 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
              ·
                have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs46 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
      ·
        have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by first | assumption | linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs48 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
        ·
          have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs50 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
          ·
            have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs52 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
            ·
              have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by first | assumption | linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ))
    (hs2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ))
    (hs2 : ¬ (0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
