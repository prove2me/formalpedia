-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20.coverage_part3
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:02.491086+00:00
-- url     : https://prove2.me/submissions/8bb42cb2-b5aa-4b76-99b6-e152e30e5e15

import Definitions.hex_b6.hex_58.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell20Final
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
import Theorems.hex_e5.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra10
import Theorems.hex_af.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra2
import Theorems.hex_2c.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra3
import Theorems.hex_be.hex_6f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra4
import Theorems.hex_89.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra5
import Theorems.hex_f8.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra6
import Theorems.hex_34.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra8
import Theorems.hex_27.hex_05.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell20_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ))
    (hs2 : ¬ (0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)))
    (hs60 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hs61 : ¬ (0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)))
    (hs63 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs64 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ)
  ·
    by_cases hs65 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
    ·
      have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs67 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
      ·
        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by first | assumption | linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs69 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
        ·
          have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs71 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
          ·
            by_cases hs72 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ)
            ·
              by_cases hs73 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs75 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs77 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs79 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs82 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs84 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                ·
                  by_cases hs85 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs87 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                    ·
                      by_cases hs88 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by first | assumption | linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs92 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                  ·
                    by_cases hs93 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs97 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs99 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs101 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                ·
                  by_cases hs102 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by first | assumption | linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
    exact tetra10 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ))
    (hs2 : ¬ (0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)))
    (hs60 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hs61 : ¬ (0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)))
    (hs63 : ¬ (0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs107 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
  ·
    by_cases hs108 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
    ·
      have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by first | assumption | linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs110 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
      ·
        have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by first | assumption | linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs112 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
        ·
          have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs114 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs116 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs118 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by first | assumption | linarith
    exact tetra10 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ))
    (hs2 : ¬ (0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)))
    (hs60 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hs61 : ¬ (0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)))
    (hs63 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ))
    (hs2 : ¬ (0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)))
    (hs60 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hs61 : ¬ (0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)))
    (hs63 : ¬ (0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
