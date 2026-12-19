-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0.coverage_part3
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:54:15.5817+00:00
-- url     : https://prove2.me/submissions/430192ff-d092-4ff5-8288-425cd24e5c6d

import Definitions.hex_28.hex_a8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell0V4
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
import Theorems.hex_92.hex_29.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra10
import Theorems.hex_72.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra11
import Theorems.hex_83.hex_39.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra2
import Theorems.hex_30.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra3
import Theorems.hex_ca.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra4
import Theorems.hex_40.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra5
import Theorems.hex_a6.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra6
import Theorems.hex_8c.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra8
import Theorems.hex_26.hex_61.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell0_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (666492 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-10142322 / 2295125 : ℝ)))
    (hs89 : ¬ (0 ≤ (9372 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-177402 / 56425 : ℝ)))
    (hs109 : 0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs110 : 0 ≤ (6680 / 427 : ℝ) * a + (-25 / 7 : ℝ) * b + (-16496 / 2135 : ℝ)
  ·
    by_cases hs111 : 0 ≤ (-1319550 / 94367 : ℝ) * a + (14375 / 3094 : ℝ) * b + (-625 / 221 : ℝ) * m + (1373349 / 188734 : ℝ)
    ·
      have hq0 : 0 ≤ (-800 / 61 : ℝ) * a + (512 / 61 : ℝ) := by linarith
      have hq1 : 0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ) := by linarith
      have hq2 : 0 ≤ (6680 / 427 : ℝ) * a + (-25 / 7 : ℝ) * b + (-16496 / 2135 : ℝ) := by linarith
      have hq3 : 0 ≤ (-1319550 / 94367 : ℝ) * a + (14375 / 3094 : ℝ) * b + (-625 / 221 : ℝ) * m + (1373349 / 188734 : ℝ) := by linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs113 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ)
      ·
        by_cases hs114 : 0 ≤ (-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (770000 / 1715283 : ℝ) * m + (2612776 / 1715283 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ) := by linarith
          have hq1 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ) := by linarith
          have hq2 : 0 ≤ (-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (770000 / 1715283 : ℝ) * m + (2612776 / 1715283 : ℝ) := by linarith
          have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (128875 / 46359 : ℝ) * m + (-118565 / 92718 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs116 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ)
          ·
            have hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ) := by linarith
            have hq1 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 : ℝ) * a + (7625 / 1717 : ℝ) * m + (74813 / 17170 : ℝ) := by linarith
            have hq3 : 0 ≤ (3200 / 301 : ℝ) * a + (-500 / 301 : ℝ) * b + (-110000 / 73831 : ℝ) * m + (-2612776 / 516817 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-380000 / 362221 : ℝ) * a + (1000000 / 362221 : ℝ) * b + (-380000 / 362221 : ℝ) * m + (380000 / 362221 : ℝ) := by linarith
            have hq1 : 0 ≤ (3060000 / 362221 : ℝ) * a + (1479500 / 362221 : ℝ) * b + (3060000 / 362221 : ℝ) * m + (-3060000 / 362221 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3332460 / 362221 : ℝ) * a + (-762500 / 362221 : ℝ) * b + (289750 / 362221 : ℝ) * m + (10142322 / 1811105 : ℝ) := by linarith
            have hq3 : 0 ≤ (652460 / 362221 : ℝ) * a + (-1717000 / 362221 : ℝ) * b + (-2969750 / 362221 : ℝ) * m + (5068783 / 1811105 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs119 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ)
        ·
          have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
          have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
          have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
          have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs121 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ)
          ·
            have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ) := by linarith
            have hq2 : 0 ≤ (-2592040 / 877381 : ℝ) * a + (220740 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ) := by linarith
            have hq3 : 0 ≤ (-34340 / 23713 : ℝ) * a + (34340 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs123 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ)
            ·
              have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ) := by linarith
              have hq2 : 0 ≤ (-66800 / 7217 : ℝ) * a + (15250 / 7217 : ℝ) * b + (32 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs125 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ)
              ·
                by_cases hs126 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
                  have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ) := by linarith
                  have hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-380000 / 362221 : ℝ) * a + (1000000 / 362221 : ℝ) * b + (-380000 / 362221 : ℝ) * m + (380000 / 362221 : ℝ) := by linarith
                have hq1 : 0 ≤ (3060000 / 362221 : ℝ) * a + (1479500 / 362221 : ℝ) * b + (3060000 / 362221 : ℝ) * m + (-3060000 / 362221 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3332460 / 362221 : ℝ) * a + (-762500 / 362221 : ℝ) * b + (289750 / 362221 : ℝ) * m + (10142322 / 1811105 : ℝ) := by linarith
                have hq3 : 0 ≤ (652460 / 362221 : ℝ) * a + (-1717000 / 362221 : ℝ) * b + (-2969750 / 362221 : ℝ) * m + (5068783 / 1811105 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs130 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ)
    ·
      have hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ) := by linarith
      have hq1 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ) := by linarith
      have hq2 : 0 ≤ (-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (770000 / 1715283 : ℝ) * m + (2612776 / 1715283 : ℝ) := by linarith
      have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (128875 / 46359 : ℝ) * m + (-118565 / 92718 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
      have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
      have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
      have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
      exact tetra10 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (666492 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-10142322 / 2295125 : ℝ)))
    (hs89 : ¬ (0 ≤ (9372 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-177402 / 56425 : ℝ)))
    (hs109 : ¬ (0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs133 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ)
  ·
    by_cases hs134 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (128875 / 46359 : ℝ) * m + (-118565 / 92718 : ℝ)
    ·
      have hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ) := by linarith
      have hq1 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ) := by linarith
      have hq2 : 0 ≤ (-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (770000 / 1715283 : ℝ) * m + (2612776 / 1715283 : ℝ) := by linarith
      have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (128875 / 46359 : ℝ) * m + (-118565 / 92718 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
      have hq1 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ) := by linarith
      have hq2 : 0 ≤ (-2592040 / 877381 : ℝ) * a + (220740 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ) := by linarith
      have hq3 : 0 ≤ (-34340 / 23713 : ℝ) * a + (34340 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by linarith
      exact tetra5 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs137 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ)
    ·
      by_cases hs138 : 0 ≤ (3200 / 301 : ℝ) * a + (-500 / 301 : ℝ) * b + (-110000 / 73831 : ℝ) * m + (-2612776 / 516817 : ℝ)
      ·
        have hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ) := by linarith
        have hq1 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ) := by linarith
        have hq2 : 0 ≤ (-10 : ℝ) * a + (7625 / 1717 : ℝ) * m + (74813 / 17170 : ℝ) := by linarith
        have hq3 : 0 ≤ (3200 / 301 : ℝ) * a + (-500 / 301 : ℝ) * b + (-110000 / 73831 : ℝ) * m + (-2612776 / 516817 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs140 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2592040 / 877381 : ℝ) * a + (220740 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ) := by linarith
          have hq3 : 0 ≤ (-34340 / 23713 : ℝ) * a + (34340 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs142 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ)
          ·
            by_cases hs143 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ)
            ·
              have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ) := by linarith
              have hq2 : 0 ≤ (-66800 / 7217 : ℝ) * a + (15250 / 7217 : ℝ) * b + (32 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs145 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
                have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
                have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs147 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ) := by linarith
                  have hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-288300 / 72703 : ℝ) * a + (-288300 / 72703 : ℝ) * b + (-130250 / 72703 : ℝ) * m + (288300 / 72703 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-49850 / 22127 : ℝ) * a + (-29700 / 3161 : ℝ) * b + (-128875 / 22127 : ℝ) * m + (128875 / 22127 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-55350 / 508921 : ℝ) * a + (511400 / 72703 : ℝ) * b + (655875 / 508921 : ℝ) * m + (-1253304 / 508921 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
            have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
            have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
            have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs151 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ)
      ·
        have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ) := by linarith
        have hq2 : 0 ≤ (-2592040 / 877381 : ℝ) * a + (220740 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ) := by linarith
        have hq3 : 0 ≤ (-34340 / 23713 : ℝ) * a + (34340 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs153 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ)
        ·
          by_cases hs154 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ)
          ·
            have hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ) := by linarith
            have hq2 : 0 ≤ (-66800 / 7217 : ℝ) * a + (15250 / 7217 : ℝ) * b + (32 / 7 : ℝ) := by linarith
            have hq3 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs156 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
              have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
              have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
              have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs158 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                have hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ) := by linarith
                have hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ) := by linarith
                have hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
                have hq1 : 0 ≤ (-288300 / 72703 : ℝ) * a + (-288300 / 72703 : ℝ) * b + (-130250 / 72703 : ℝ) * m + (288300 / 72703 : ℝ) := by linarith
                have hq2 : 0 ≤ (-49850 / 22127 : ℝ) * a + (-29700 / 3161 : ℝ) * b + (-128875 / 22127 : ℝ) * m + (128875 / 22127 : ℝ) := by linarith
                have hq3 : 0 ≤ (-55350 / 508921 : ℝ) * a + (511400 / 72703 : ℝ) * b + (655875 / 508921 : ℝ) * m + (-1253304 / 508921 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs161 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ)
          ·
            have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
            have hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ) := by linarith
            have hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ) := by linarith
            have hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs163 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
              have hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ) := by linarith
              have hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ) := by linarith
              have hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ) := by linarith
              have hq1 : 0 ≤ (-288300 / 72703 : ℝ) * a + (-288300 / 72703 : ℝ) * b + (-130250 / 72703 : ℝ) * m + (288300 / 72703 : ℝ) := by linarith
              have hq2 : 0 ≤ (-49850 / 22127 : ℝ) * a + (-29700 / 3161 : ℝ) * b + (-128875 / 22127 : ℝ) * m + (128875 / 22127 : ℝ) := by linarith
              have hq3 : 0 ≤ (-55350 / 508921 : ℝ) * a + (511400 / 72703 : ℝ) * b + (655875 / 508921 : ℝ) * m + (-1253304 / 508921 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (666492 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-10142322 / 2295125 : ℝ)))
    (hs89 : ¬ (0 ≤ (9372 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-177402 / 56425 : ℝ)))
    (hs109 : 0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (666492 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-10142322 / 2295125 : ℝ)))
    (hs89 : ¬ (0 ≤ (9372 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-177402 / 56425 : ℝ)))
    (hs109 : ¬ (0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0
