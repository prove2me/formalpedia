-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:16:36.839568+00:00
-- url     : https://prove2.me/submissions/ef80f122-b5e5-4da9-859d-4448d297fada

import Definitions.hex_4e.hex_5d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell8Final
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
import Theorems.hex_74.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra0
import Theorems.hex_f1.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra1
import Theorems.hex_52.hex_71.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra11
import Theorems.hex_df.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra2
import Theorems.hex_3e.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra3
import Theorems.hex_2f.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra4
import Theorems.hex_b0.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra5
import Theorems.hex_41.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra6
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ))
    (hs2 : 0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (6820 / 147 : ℝ) * a + (-50 / 3 : ℝ) * m + (-2965 / 147 : ℝ)
  ·
    have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (6820 / 147 : ℝ) * a + (-50 / 3 : ℝ) * m + (-2965 / 147 : ℝ) := by first | assumption | linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (7451 / 1155 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-18328 / 5775 : ℝ)
    ·
      by_cases hs6 : 0 ≤ (14041 / 2695 : ℝ) * a + (5 / 22 : ℝ) * b + (-25 / 11 : ℝ) * m + (-29873 / 13475 : ℝ)
      ·
        have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (7451 / 1155 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-18328 / 5775 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (14041 / 2695 : ℝ) * a + (5 / 22 : ℝ) * b + (-25 / 11 : ℝ) * m + (-29873 / 13475 : ℝ) := by first | assumption | linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs8 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ)
        ·
          by_cases hs9 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ)
            ·
              have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs15 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ)
      ·
        by_cases hs16 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs18 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ)
          ·
            have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs21 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ)
        ·
          have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ))
    (hs2 : ¬ (0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ)))
    (hs24 : 0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs25 : 0 ≤ (7451 / 1155 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-18328 / 5775 : ℝ)
  ·
    have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (7451 / 1155 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-18328 / 5775 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (14041 / 2695 : ℝ) * a + (5 / 22 : ℝ) * b + (-25 / 11 : ℝ) * m + (-29873 / 13475 : ℝ) := by first | assumption | linarith
    exact tetra1 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs27 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ)
    ·
      by_cases hs28 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ)
      ·
        have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs30 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ)
        ·
          by_cases hs31 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ)
          ·
            by_cases hs32 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ)
            ·
              have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs34 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs36 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs41 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ)
      ·
        by_cases hs42 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ)
        ·
          by_cases hs43 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ)
          ·
            have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs45 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs47 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs51 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ)
        ·
          by_cases hs52 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ)
          ·
            have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs54 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs60 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-380000 / 351117 : ℝ) * a + (-380000 / 351117 : ℝ) * b + (1000000 / 351117 : ℝ) * m + (380000 / 351117 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (482500 / 117039 : ℝ) * a + (482500 / 117039 : ℝ) * b + (270250 / 117039 : ℝ) * m + (-482500 / 117039 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (2210920 / 351117 : ℝ) * a + (-1300250 / 351117 : ℝ) * b + (-1198250 / 351117 : ℝ) * m + (-455335 / 351117 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-3278420 / 351117 : ℝ) * a + (232750 / 351117 : ℝ) * b + (-612500 / 351117 : ℝ) * m + (1873952 / 351117 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-380000 / 351117 : ℝ) * a + (-380000 / 351117 : ℝ) * b + (1000000 / 351117 : ℝ) * m + (380000 / 351117 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (482500 / 117039 : ℝ) * a + (482500 / 117039 : ℝ) * b + (270250 / 117039 : ℝ) * m + (-482500 / 117039 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (2210920 / 351117 : ℝ) * a + (-1300250 / 351117 : ℝ) * b + (-1198250 / 351117 : ℝ) * m + (-455335 / 351117 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-3278420 / 351117 : ℝ) * a + (232750 / 351117 : ℝ) * b + (-612500 / 351117 : ℝ) * m + (1873952 / 351117 : ℝ) := by first | assumption | linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ))
    (hs2 : 0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ))
    (hs2 : ¬ (0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ)))
    (hs24 : 0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
