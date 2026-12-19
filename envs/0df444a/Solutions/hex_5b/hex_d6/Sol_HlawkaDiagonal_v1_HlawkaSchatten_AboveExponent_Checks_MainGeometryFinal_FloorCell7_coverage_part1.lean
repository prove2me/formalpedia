-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:50:49.980165+00:00
-- url     : https://prove2.me/submissions/eb2a0a52-e16b-434f-9ff1-32a69a510866

import Definitions.hex_dc.hex_a3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell7Final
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
import Theorems.hex_54.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra0
import Theorems.hex_c8.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra1
import Theorems.hex_a9.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra2
import Theorems.hex_db.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra3
import Theorems.hex_cf.hex_1a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra4
import Theorems.hex_f4.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra5
import Theorems.hex_aa.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra6
import Theorems.hex_19.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra7
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-325 / 66 : ℝ) * a + (-1250 / 209 : ℝ) * m + (141 / 22 : ℝ)
  ·
    have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
    have hq1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ) := by linarith
    have hq2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ) := by linarith
    have hq3 : 0 ≤ (-325 / 66 : ℝ) * a + (-1250 / 209 : ℝ) * m + (141 / 22 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
    ·
      by_cases hs6 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
        have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
        have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
        have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs8 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
        ·
          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs12 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
            ·
              have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs14 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs17 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
      ·
        by_cases hs18 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
        ·
          have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
          have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
          have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
          have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs20 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs22 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ)
            ·
              by_cases hs23 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
              ·
                have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs25 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs28 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs31 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
        ·
          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs33 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
          ·
            have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs35 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs39 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
  ·
    have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
    have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
    have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
    have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
    exact tetra1 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs41 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
    ·
      by_cases hs42 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
      ·
        by_cases hs43 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
        ·
          have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
          have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
          have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
          have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs45 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs47 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
            ·
              by_cases hs48 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ)
              ·
                by_cases hs49 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
                ·
                  have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs51 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                  ·
                    by_cases hs52 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs56 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                ·
                  by_cases hs57 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                  ·
                    by_cases hs58 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs63 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
              ·
                by_cases hs64 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
        have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
        have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs71 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs73 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
        ·
          by_cases hs74 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
          ·
            have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs76 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
            ·
              by_cases hs77 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
          have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)),
∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)),
∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
