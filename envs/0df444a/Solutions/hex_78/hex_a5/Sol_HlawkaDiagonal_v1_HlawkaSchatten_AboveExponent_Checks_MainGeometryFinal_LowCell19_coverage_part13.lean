-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part13
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:14:15.979717+00:00
-- url     : https://prove2.me/submissions/f428b2ec-041f-4392-9454-1da5095d13c4

import Definitions.hex_85.hex_fc.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell19Final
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
import Theorems.hex_bc.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra10
import Theorems.hex_ef.hex_85.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra11
import Theorems.hex_39.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra12
import Theorems.hex_ff.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra13
import Theorems.hex_06.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra14
import Theorems.hex_ca.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra15
import Theorems.hex_41.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra6
import Theorems.hex_d3.hex_ab.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra7
import Theorems.hex_f3.hex_6f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra8
import Theorems.hex_ff.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)))
    (hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ))
    (hs400 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ))
    (hs401 : ¬ (0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)))
    (hs403 : ¬ (0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs405 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
  ·
    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by first | assumption | linarith
    exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs407 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
    ·
      by_cases hs408 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
      ·
        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs410 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
        ·
          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
          exact tetra13 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs412 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
          ·
            have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
            exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs414 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs416 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs418 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs420 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by first | assumption | linarith
                    exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs423 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
      ·
        by_cases hs424 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
        ·
          by_cases hs425 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
          ·
            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs427 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by first | assumption | linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs429 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs431 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs433 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs435 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by first | assumption | linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
                      exact tetra15 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs438 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
          ·
            have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
            exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs440 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs442 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs444 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs446 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by first | assumption | linarith
                    exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
        exact tetra15 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)))
    (hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ))
    (hs400 : ¬ (0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs450 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
  ·
    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by first | assumption | linarith
    exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs452 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
    ·
      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by first | assumption | linarith
      exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs454 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
      ·
        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
        exact tetra13 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs456 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs458 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
          ·
            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs460 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs462 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs464 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs466 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by first | assumption | linarith
                    exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)))
    (hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ))
    (hs400 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ))
    (hs401 : ¬ (0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)))
    (hs403 : ¬ (0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)))
    (hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ))
    (hs400 : ¬ (0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
