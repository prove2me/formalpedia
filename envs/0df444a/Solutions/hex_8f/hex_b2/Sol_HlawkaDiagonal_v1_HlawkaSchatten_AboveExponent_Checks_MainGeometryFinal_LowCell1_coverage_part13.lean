-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1.coverage_part13
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:29:35.618205+00:00
-- url     : https://prove2.me/submissions/767d34d9-4659-4460-936b-e380feeb4f2e

import Definitions.hex_bf.hex_8c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell1Final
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
import Theorems.hex_e6.hex_75.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra10
import Theorems.hex_85.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra12
import Theorems.hex_96.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra13
import Theorems.hex_fa.hex_de.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra2
import Theorems.hex_f7.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra3
import Theorems.hex_71.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra4
import Theorems.hex_9f.hex_63.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra5
import Theorems.hex_80.hex_2a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra6
import Theorems.hex_6e.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra8
import Theorems.hex_0c.hex_60.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ)))
    (hs187 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    (hs188 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ))
    (hs189 : ¬ (0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ)))
    (hs191 : ¬ (0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs303 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
  ·
    have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by first | assumption | linarith
    exact tetra3 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs305 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ)
    ·
      have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ) := by first | assumption | linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs307 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
      ·
        by_cases hs308 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs310 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
          ·
            have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs312 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ)
            ·
              have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs314 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ)
              ·
                have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs316 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ)
                ·
                  have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ) := by first | assumption | linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs318 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-17125 / 2554 : ℝ) * a + (-2325 / 5108 : ℝ) * b + (-17125 / 2554 : ℝ) * m + (17125 / 2554 : ℝ) := by first | assumption | linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs320 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ)
                    ·
                      by_cases hs321 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs323 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                          have hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ) := by first | assumption | linarith
                          have hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ) := by first | assumption | linarith
                          have hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ) := by first | assumption | linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                          have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                          have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                          have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                          exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs326 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ) := by first | assumption | linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ)))
    (hs187 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    (hs188 : ¬ (0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ)))
    (hs330 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs331 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ)
  ·
    have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ) := by first | assumption | linarith
    exact tetra2 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs333 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
    ·
      by_cases hs334 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by first | assumption | linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs336 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)
        ·
          by_cases hs337 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs339 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
            ·
              by_cases hs340 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs342 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs344 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs346 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ) := by first | assumption | linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs350 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs352 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
            ·
              have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs355 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ) := by first | assumption | linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs357 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
        ·
          by_cases hs358 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs360 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
            ·
              have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs362 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ)
              ·
                have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs364 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ)
                ·
                  have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs366 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs368 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ)
                    ·
                      have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-17125 / 2554 : ℝ) * a + (-2325 / 5108 : ℝ) * b + (-17125 / 2554 : ℝ) * m + (17125 / 2554 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs370 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs372 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                          have hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ) := by first | assumption | linarith
                          have hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ) := by first | assumption | linarith
                          have hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ) := by first | assumption | linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                          have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                          have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                          have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                          exact tetra13 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ)))
    (hs187 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    (hs188 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ))
    (hs189 : ¬ (0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ)))
    (hs191 : ¬ (0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ)))
    (hs187 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    (hs188 : ¬ (0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ)))
    (hs330 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
