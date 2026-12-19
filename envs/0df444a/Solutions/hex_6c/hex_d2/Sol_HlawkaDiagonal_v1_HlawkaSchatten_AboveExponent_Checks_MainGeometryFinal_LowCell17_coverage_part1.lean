-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:11:09.748396+00:00
-- url     : https://prove2.me/submissions/dcbffea0-9144-4c22-a1ff-2dd9f3644211

import Definitions.hex_22.hex_e7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell17Final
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
import Theorems.hex_7c.hex_2a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra0
import Theorems.hex_17.hex_eb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra1
import Theorems.hex_31.hex_71.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra2
import Theorems.hex_31.hex_a5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra5
import Theorems.hex_2e.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra6
import Theorems.hex_64.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra7
import Theorems.hex_ae.hex_85.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra8
import Theorems.hex_04.hex_4f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell17_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hs3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by first | assumption | linarith
  have hq1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ) := by first | assumption | linarith
  have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ) := by first | assumption | linarith
  have hq3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by first | assumption | linarith
  exact tetra0 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hs3 : ¬ (0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs5 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
  ·
    by_cases hs6 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
    ·
      have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by first | assumption | linarith
      exact tetra1 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs8 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
      ·
        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs10 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs12 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs14 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs16 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs20 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs23 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
    ·
      by_cases hs24 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
      ·
        have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs26 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs28 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs30 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ)
            ·
              by_cases hs31 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs33 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs35 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs37 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs40 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs44 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs47 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
      ·
        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs49 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs51 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs53 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs55 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs57 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by first | assumption | linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hs3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hs3 : ¬ (0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
