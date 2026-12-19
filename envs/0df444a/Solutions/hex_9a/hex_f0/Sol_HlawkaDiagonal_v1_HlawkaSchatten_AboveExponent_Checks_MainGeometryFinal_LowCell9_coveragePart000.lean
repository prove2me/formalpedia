-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart000
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:18:07.936679+00:00
-- url     : https://prove2.me/submissions/a8fd37e4-9e42-4cf3-a659-4aaaa7484835

import Definitions.hex_0f.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell9DataSplitV1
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
import Theorems.hex_41.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra0
import Theorems.hex_9e.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra2
import Theorems.hex_8d.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra3
import Theorems.hex_bc.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra4
import Theorems.hex_6c.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra5
import Theorems.hex_b1.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra6
import Theorems.hex_3c.hex_a9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra7
import Theorems.hex_b5.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra8
import Theorems.hex_0d.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ))
    (hs2 : 0 ≤ (302275 / 17919 : ℝ) * a + (-2500 / 543 : ℝ) * b + (10000 / 543 : ℝ) * m + (-104455 / 5973 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-1693 / 99 : ℝ) * a + (-50 / 3 : ℝ) * m + (986 / 55 : ℝ)
  ·
    have hq0 : 0 ≤ (50 / 11 : ℝ) * a + (-30 / 11 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (302275 / 17919 : ℝ) * a + (-2500 / 543 : ℝ) * b + (10000 / 543 : ℝ) * m + (-104455 / 5973 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-1693 / 99 : ℝ) * a + (-50 / 3 : ℝ) * m + (986 / 55 : ℝ) := by first | assumption | linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ)
    ·
      have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs7 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
      ·
        by_cases hs8 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)
        ·
          by_cases hs9 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ)
          ·
            have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
            ·
              have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs13 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)
              ·
                by_cases hs14 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ)
                ·
                  have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5 / 2 : ℝ) * a + (3375 / 1693 : ℝ) * m + (2680 / 1693 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs20 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
          ·
            have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs22 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)
            ·
              by_cases hs23 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ)
              ·
                have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs25 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ)
                ·
                  have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs27 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs30 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ)
              ·
                have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs32 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ)
                ·
                  have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs35 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
        ·
          have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs37 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)
          ·
            by_cases hs38 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ)
            ·
              have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs40 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ)
              ·
                have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ)
                ·
                  have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs44 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs46 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5 / 2 : ℝ) * a + (3375 / 1693 : ℝ) * m + (2680 / 1693 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs49 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ)
            ·
              have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs51 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ)
              ·
                have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs53 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ)
                ·
                  have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs55 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5 / 2 : ℝ) * a + (3375 / 1693 : ℝ) * m + (2680 / 1693 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
