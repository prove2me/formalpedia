-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part16
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:14:42.823489+00:00
-- url     : https://prove2.me/submissions/0f1000e4-abda-4113-ac11-b4b04e39ba59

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
import Theorems.hex_1e.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra5
import Theorems.hex_41.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra6
import Theorems.hex_d3.hex_ab.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra7
import Theorems.hex_f3.hex_6f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra8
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
    (hs392 : ¬ (0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)))
    (hs506 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs508 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ))
    (hs509 : ¬ (0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)))
    (hs511 : ¬ (0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs513 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
  ·
    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by first | assumption | linarith
    exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs515 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
    ·
      by_cases hs516 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
      ·
        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by first | assumption | linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs518 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by first | assumption | linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs520 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
          ·
            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
            exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs522 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
            ·
              have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs524 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs526 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs528 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs530 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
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
      by_cases hs533 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
      ·
        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs535 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
        ·
          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
          exact tetra13 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs537 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
          ·
            by_cases hs538 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by first | assumption | linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs540 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs542 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs544 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs546 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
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
            by_cases hs549 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
            ·
              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs551 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs553 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs555 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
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
    (hs392 : ¬ (0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)))
    (hs506 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs508 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs558 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
  ·
    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by first | assumption | linarith
    exact tetra5 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs560 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
    ·
      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by first | assumption | linarith
      exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs562 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
      ·
        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by first | assumption | linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs564 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by first | assumption | linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs566 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
          ·
            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
            exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs568 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
            ·
              have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by first | assumption | linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs570 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs572 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by first | assumption | linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs574 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs576 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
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
    (hs392 : ¬ (0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)))
    (hs506 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs508 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ))
    (hs509 : ¬ (0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)))
    (hs511 : ¬ (0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ))),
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
    (hs392 : ¬ (0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)))
    (hs506 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs508 : ¬ (0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
