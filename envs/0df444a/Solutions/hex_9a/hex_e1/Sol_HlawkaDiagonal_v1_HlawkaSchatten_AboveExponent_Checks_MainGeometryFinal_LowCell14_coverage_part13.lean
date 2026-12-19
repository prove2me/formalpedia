-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part13
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:59:30.445481+00:00
-- url     : https://prove2.me/submissions/19f0c518-b301-4b6c-892b-6688905b633b

import Definitions.hex_d2.hex_e5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell14Final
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
import Theorems.hex_83.hex_2c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra10
import Theorems.hex_8f.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra11
import Theorems.hex_5d.hex_6b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra12
import Theorems.hex_48.hex_e8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra13
import Theorems.hex_b8.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra14
import Theorems.hex_7c.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra7
import Theorems.hex_01.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra8
import Theorems.hex_66.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : ¬ (0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)))
    (hs313 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)))
    (hs341 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs379 : ¬ (0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)))
    (hs383 : ¬ (0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)))
    (hs401 : ¬ (0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)))
    (hs403 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs404 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ)
  ·
    have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
    have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
    have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
    have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
    exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs406 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ)
    ·
      have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
      have hq1 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ) := by linarith
      have hq2 : 0 ≤ (-11464100 / 1249391 : ℝ) * a + (6658750 / 1249391 : ℝ) * b + (20 / 13 : ℝ) := by linarith
      have hq3 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs408 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ)
      ·
        have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
        have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
        have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
        have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
        exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs410 : 0 ≤ (2680900 / 1423401 : ℝ) * a + (-7486250 / 1423401 : ℝ) * b + (-2402675 / 1423401 : ℝ) * m + (2402675 / 1423401 : ℝ)
        ·
          by_cases hs411 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ)
          ·
            have hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ) := by linarith
            have hq1 : 0 ≤ (-42500 / 8841 : ℝ) * a + (-42500 / 8841 : ℝ) * b + (31175 / 8841 : ℝ) * m + (-10546 / 8841 : ℝ) := by linarith
            have hq2 : 0 ≤ (2680900 / 1423401 : ℝ) * a + (-7486250 / 1423401 : ℝ) * b + (-2402675 / 1423401 : ℝ) * m + (2402675 / 1423401 : ℝ) := by linarith
            have hq3 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs413 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ)
            ·
              have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ) := by linarith
              have hq2 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ) := by linarith
              have hq3 : 0 ≤ (-11250 / 2747 : ℝ) * a + (-11250 / 2747 : ℝ) * b + (-25 / 4 : ℝ) * m + (75875 / 10988 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
              have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs416 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ)
          ·
            have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ) := by linarith
            have hq2 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ) := by linarith
            have hq3 : 0 ≤ (-11250 / 2747 : ℝ) * a + (-11250 / 2747 : ℝ) * b + (-25 / 4 : ℝ) * m + (75875 / 10988 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
            have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
            have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : ¬ (0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)))
    (hs313 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)))
    (hs341 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs379 : ¬ (0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)))
    (hs383 : ¬ (0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)))
    (hs401 : ¬ (0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)))
    (hs403 : ¬ (0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs419 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ)
  ·
    by_cases hs420 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ)
    ·
      have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
      have hq1 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ) := by linarith
      have hq2 : 0 ≤ (-11464100 / 1249391 : ℝ) * a + (6658750 / 1249391 : ℝ) * b + (20 / 13 : ℝ) := by linarith
      have hq3 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs422 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ)
      ·
        by_cases hs423 : 0 ≤ (5000 / 8841 : ℝ) * a + (5000 / 8841 : ℝ) * b + (-68675 / 8841 : ℝ) * m + (56887 / 8841 : ℝ)
        ·
          have hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ) := by linarith
          have hq1 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ) := by linarith
          have hq2 : 0 ≤ (156325 / 67781 : ℝ) * a + (-1381875 / 135562 : ℝ) * b + (2163500 / 203343 : ℝ) * m + (-563011 / 67781 : ℝ) := by linarith
          have hq3 : 0 ≤ (5000 / 8841 : ℝ) * a + (5000 / 8841 : ℝ) * b + (-68675 / 8841 : ℝ) * m + (56887 / 8841 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
          have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
          have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs426 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ)
        ·
          have hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ) := by linarith
          have hq1 : 0 ≤ (-42500 / 8841 : ℝ) * a + (-42500 / 8841 : ℝ) * b + (31175 / 8841 : ℝ) * m + (-10546 / 8841 : ℝ) := by linarith
          have hq2 : 0 ≤ (2680900 / 1423401 : ℝ) * a + (-7486250 / 1423401 : ℝ) * b + (-2402675 / 1423401 : ℝ) * m + (2402675 / 1423401 : ℝ) := by linarith
          have hq3 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs428 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ)
          ·
            by_cases hs429 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ)
            ·
              have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ) := by linarith
              have hq2 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ) := by linarith
              have hq3 : 0 ≤ (-11250 / 2747 : ℝ) * a + (-11250 / 2747 : ℝ) * b + (-25 / 4 : ℝ) * m + (75875 / 10988 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
              have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-9500 / 2389 : ℝ) * a + (25000 / 2389 : ℝ) * b + (-9500 / 2389 : ℝ) * m + (9500 / 2389 : ℝ) := by linarith
            have hq1 : 0 ≤ (559590 / 117061 : ℝ) * a + (-388125 / 117061 : ℝ) * b + (260965 / 117061 : ℝ) * m + (-308745 / 117061 : ℝ) := by linarith
            have hq2 : 0 ≤ (-513040 / 117061 : ℝ) * a + (265625 / 117061 : ℝ) * b + (2068865 / 468244 : ℝ) * m + (-1409501 / 468244 : ℝ) := by linarith
            have hq3 : 0 ≤ (8550 / 2389 : ℝ) * a + (-22500 / 2389 : ℝ) * b + (-25525 / 9556 : ℝ) * m + (25525 / 9556 : ℝ) := by linarith
            exact tetra13 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs433 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ)
    ·
      by_cases hs434 : 0 ≤ (5000 / 8841 : ℝ) * a + (5000 / 8841 : ℝ) * b + (-68675 / 8841 : ℝ) * m + (56887 / 8841 : ℝ)
      ·
        have hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ) := by linarith
        have hq1 : 0 ≤ (-1446475 / 203343 : ℝ) * a + (2190625 / 406686 : ℝ) * b + (-1446475 / 203343 : ℝ) * m + (1446475 / 203343 : ℝ) := by linarith
        have hq2 : 0 ≤ (156325 / 67781 : ℝ) * a + (-1381875 / 135562 : ℝ) * b + (2163500 / 203343 : ℝ) * m + (-563011 / 67781 : ℝ) := by linarith
        have hq3 : 0 ≤ (5000 / 8841 : ℝ) * a + (5000 / 8841 : ℝ) * b + (-68675 / 8841 : ℝ) * m + (56887 / 8841 : ℝ) := by linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
        have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
        have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
        have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
        exact tetra12 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs437 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ)
      ·
        have hq0 : 0 ≤ (12500 / 2947 : ℝ) * a + (12500 / 2947 : ℝ) * b + (12500 / 2947 : ℝ) * m + (-12500 / 2947 : ℝ) := by linarith
        have hq1 : 0 ≤ (-42500 / 8841 : ℝ) * a + (-42500 / 8841 : ℝ) * b + (31175 / 8841 : ℝ) * m + (-10546 / 8841 : ℝ) := by linarith
        have hq2 : 0 ≤ (2680900 / 1423401 : ℝ) * a + (-7486250 / 1423401 : ℝ) * b + (-2402675 / 1423401 : ℝ) * m + (2402675 / 1423401 : ℝ) := by linarith
        have hq3 : 0 ≤ (-625300 / 474467 : ℝ) * a + (2763750 / 474467 : ℝ) * b + (-8654000 / 1423401 : ℝ) * m + (2252044 / 474467 : ℝ) := by linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs439 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ)
        ·
          by_cases hs440 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ)
          ·
            have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1398975 / 85157 : ℝ) * a + (1940625 / 170314 : ℝ) * b + (-475 / 62 : ℝ) * m + (1543725 / 170314 : ℝ) := by linarith
            have hq2 : 0 ≤ (1360225 / 85157 : ℝ) * a + (-2018125 / 170314 : ℝ) * b + (1725 / 124 : ℝ) * m + (-4850947 / 340628 : ℝ) := by linarith
            have hq3 : 0 ≤ (-11250 / 2747 : ℝ) * a + (-11250 / 2747 : ℝ) * b + (-25 / 4 : ℝ) * m + (75875 / 10988 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
            have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
            have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs443 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ)
          ·
            by_cases hs444 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ)
            ·
              have hq0 : 0 ≤ (12500 / 2747 : ℝ) * a + (12500 / 2747 : ℝ) * b + (-2000 / 2747 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1250 / 2747 : ℝ) * a + (-1250 / 2747 : ℝ) * b + (25 / 4 : ℝ) * m + (-56887 / 10988 : ℝ) := by linarith
              have hq2 : 0 ≤ (583975 / 189543 : ℝ) * a + (-3570625 / 379086 : ℝ) * b + (96107 / 189543 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1360225 / 189543 : ℝ) * a + (2018125 / 379086 : ℝ) * b + (-25 / 4 : ℝ) * m + (4850947 / 758172 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs446 : 0 ≤ (-513040 / 117061 : ℝ) * a + (265625 / 117061 : ℝ) * b + (2068865 / 468244 : ℝ) * m + (-1409501 / 468244 : ℝ)
              ·
                have hq0 : 0 ≤ (-9500 / 2389 : ℝ) * a + (25000 / 2389 : ℝ) * b + (-9500 / 2389 : ℝ) * m + (9500 / 2389 : ℝ) := by linarith
                have hq1 : 0 ≤ (559590 / 117061 : ℝ) * a + (-388125 / 117061 : ℝ) * b + (260965 / 117061 : ℝ) * m + (-308745 / 117061 : ℝ) := by linarith
                have hq2 : 0 ≤ (-513040 / 117061 : ℝ) * a + (265625 / 117061 : ℝ) * b + (2068865 / 468244 : ℝ) * m + (-1409501 / 468244 : ℝ) := by linarith
                have hq3 : 0 ≤ (8550 / 2389 : ℝ) * a + (-22500 / 2389 : ℝ) * b + (-25525 / 9556 : ℝ) * m + (25525 / 9556 : ℝ) := by linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-9500 / 2389 : ℝ) * a + (25000 / 2389 : ℝ) * b + (-9500 / 2389 : ℝ) * m + (9500 / 2389 : ℝ) := by linarith
                have hq1 : 0 ≤ (578590 / 164841 : ℝ) * a + (-438125 / 164841 : ℝ) * b + (578590 / 164841 : ℝ) * m + (-578590 / 164841 : ℝ) := by linarith
                have hq2 : 0 ≤ (-1821430 / 494523 : ℝ) * a + (-2798125 / 494523 : ℝ) * b + (2299595 / 494523 : ℝ) * m + (-1145708 / 494523 : ℝ) := by linarith
                have hq3 : 0 ≤ (2052160 / 494523 : ℝ) * a + (-1062500 / 494523 : ℝ) * b + (-2068865 / 494523 : ℝ) * m + (1409501 / 494523 : ℝ) := by linarith
                exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-9500 / 2389 : ℝ) * a + (25000 / 2389 : ℝ) * b + (-9500 / 2389 : ℝ) * m + (9500 / 2389 : ℝ) := by linarith
            have hq1 : 0 ≤ (578590 / 164841 : ℝ) * a + (-438125 / 164841 : ℝ) * b + (578590 / 164841 : ℝ) * m + (-578590 / 164841 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1821430 / 494523 : ℝ) * a + (-2798125 / 494523 : ℝ) * b + (2299595 / 494523 : ℝ) * m + (-1145708 / 494523 : ℝ) := by linarith
            have hq3 : 0 ≤ (2052160 / 494523 : ℝ) * a + (-1062500 / 494523 : ℝ) * b + (-2068865 / 494523 : ℝ) * m + (1409501 / 494523 : ℝ) := by linarith
            exact tetra14 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : ¬ (0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)))
    (hs313 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)))
    (hs341 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs379 : ¬ (0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)))
    (hs383 : ¬ (0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)))
    (hs401 : ¬ (0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)))
    (hs403 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : ¬ (0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)))
    (hs313 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)))
    (hs341 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs379 : ¬ (0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)))
    (hs383 : ¬ (0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)))
    (hs401 : ¬ (0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)))
    (hs403 : ¬ (0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
