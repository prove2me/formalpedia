-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7.coverage_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:13:40.932679+00:00
-- url     : https://prove2.me/submissions/963d4bba-72b5-41b2-98b3-4123d076f768

import Definitions.hex_21.hex_bc.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell7Final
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
import Theorems.hex_67.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra10
import Theorems.hex_d2.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra11
import Theorems.hex_c6.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra2
import Theorems.hex_c3.hex_1f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra3
import Theorems.hex_aa.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra4
import Theorems.hex_60.hex_8f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra5
import Theorems.hex_89.hex_6b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra6
import Theorems.hex_e0.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra7
import Theorems.hex_e7.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra8
import Theorems.hex_49.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell7_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hs2 : ¬ (0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ)))
    (hs44 : ¬ (0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ)))
    (hs86 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ))
    (hs87 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs88 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ)
  ·
    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ) := by first | assumption | linarith
    exact tetra2 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs90 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
    ·
      have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by first | assumption | linarith
      exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs92 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by first | assumption | linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs94 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs96 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
          ·
            by_cases hs97 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by first | assumption | linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hs2 : ¬ (0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ)))
    (hs44 : ¬ (0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ)))
    (hs86 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ))
    (hs87 : ¬ (0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs101 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ)
  ·
    by_cases hs102 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
    ·
      have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-1065 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (489 / 224 : ℝ) := by first | assumption | linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs104 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by first | assumption | linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs106 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs108 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs110 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs112 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-45 / 4 : ℝ) * a + (5 : ℝ) * b + (25 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (687 / 40 : ℝ) * a + (-57 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ) := by first | assumption | linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs115 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
    ·
      have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by first | assumption | linarith
      exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs117 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by first | assumption | linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs119 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ)
        ·
          by_cases hs120 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
          ·
            by_cases hs121 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs123 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs125 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs127 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-45 / 4 : ℝ) * a + (5 : ℝ) * b + (25 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (687 / 40 : ℝ) * a + (-57 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs129 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (14975 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (-13187 / 1788 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (15925 / 1341 : ℝ) * a + (-6425 / 1341 : ℝ) * b + (-12500 / 1341 : ℝ) * m + (-4750 / 1341 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-85825 / 5364 : ℝ) * a + (9275 / 1341 : ℝ) * b + (5000 / 1341 : ℝ) * m + (41125 / 5364 : ℝ) := by first | assumption | linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs133 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ)
          ·
            by_cases hs134 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs136 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs138 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-45 / 4 : ℝ) * a + (5 : ℝ) * b + (25 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (687 / 40 : ℝ) * a + (-57 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ) := by first | assumption | linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs140 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by first | assumption | linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (14975 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (-13187 / 1788 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (15925 / 1341 : ℝ) * a + (-6425 / 1341 : ℝ) * b + (-12500 / 1341 : ℝ) * m + (-4750 / 1341 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-85825 / 5364 : ℝ) * a + (9275 / 1341 : ℝ) * b + (5000 / 1341 : ℝ) * m + (41125 / 5364 : ℝ) := by first | assumption | linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs143 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs145 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-45 / 4 : ℝ) * a + (5 : ℝ) * b + (25 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (687 / 40 : ℝ) * a + (-57 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ) := by first | assumption | linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs147 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by first | assumption | linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (14975 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (-13187 / 1788 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (15925 / 1341 : ℝ) * a + (-6425 / 1341 : ℝ) * b + (-12500 / 1341 : ℝ) * m + (-4750 / 1341 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-85825 / 5364 : ℝ) * a + (9275 / 1341 : ℝ) * b + (5000 / 1341 : ℝ) * m + (41125 / 5364 : ℝ) := by first | assumption | linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hs2 : ¬ (0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ)))
    (hs44 : ¬ (0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ)))
    (hs86 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ))
    (hs87 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hs2 : ¬ (0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ)))
    (hs44 : ¬ (0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ)))
    (hs86 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ))
    (hs87 : ¬ (0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
