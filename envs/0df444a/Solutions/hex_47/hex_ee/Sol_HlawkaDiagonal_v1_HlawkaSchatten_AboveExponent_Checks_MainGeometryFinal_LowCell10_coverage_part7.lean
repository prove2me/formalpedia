-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10.coverage_part7
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:46:14.105691+00:00
-- url     : https://prove2.me/submissions/fab1a04f-6992-4276-b30b-7f699cbc39b9

import Definitions.hex_6e.hex_66.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell10Final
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
import Theorems.hex_06.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra10
import Theorems.hex_c4.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra11
import Theorems.hex_27.hex_c2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra12
import Theorems.hex_da.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra13
import Theorems.hex_6b.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra14
import Theorems.hex_cd.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra15
import Theorems.hex_15.hex_19.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra4
import Theorems.hex_0b.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra5
import Theorems.hex_40.hex_9a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra6
import Theorems.hex_eb.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : ¬ (0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)))
    (hs82 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs118 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs120 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs121 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs123 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs125 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)))
    (hs149 : ¬ (0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)))
    (hs151 : ¬ (0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)))
    (hs153 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs187 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
  ·
    have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
    have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
    have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
    exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs189 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
    ·
      have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
      have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
      exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs191 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
      ·
        have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
        have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs193 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
          have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
          have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
          have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs195 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
          ·
            have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
            have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
            have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
            have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
            exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs197 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
            ·
              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
              have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
              have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
              exact tetra14 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
              have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
              have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
              have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : ¬ (0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)))
    (hs82 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs118 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs120 : ¬ (0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs200 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
  ·
    have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
    have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
    have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
    have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
    exact tetra4 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs202 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
    ·
      by_cases hs203 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
      ·
        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
        have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs205 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
        ·
          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
          have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
          have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs207 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
          ·
            have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
            have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
            have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
            have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs209 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
            ·
              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
              have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
              have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
              exact tetra14 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs211 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs213 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs215 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs217 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                      have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs220 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
      ·
        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
        have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
        have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
        have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs222 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
          have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
          have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
          have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs224 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
          ·
            have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
            have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
            have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
            have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
            exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs226 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
              have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs228 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs230 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs232 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs234 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                      have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs236 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                        have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                        have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                        have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                        have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : ¬ (0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)))
    (hs82 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs118 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs120 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs121 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs123 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs125 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)))
    (hs149 : ¬ (0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)))
    (hs151 : ¬ (0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)))
    (hs153 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : ¬ (0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)))
    (hs82 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs118 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs120 : ¬ (0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
