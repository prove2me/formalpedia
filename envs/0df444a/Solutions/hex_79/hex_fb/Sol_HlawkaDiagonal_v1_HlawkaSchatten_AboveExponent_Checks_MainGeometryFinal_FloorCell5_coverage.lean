-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:53:46.287423+00:00
-- url     : https://prove2.me/submissions/79e39b5e-39ca-47a0-969d-5ed396a845f2

import Definitions.hex_4d.hex_28.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell5Final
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
import Theorems.hex_46.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part1
import Theorems.hex_36.hex_a5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part2
import Theorems.hex_e1.hex_9f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part3
import Theorems.hex_ff.hex_e8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part4
import Theorems.hex_8c.hex_88.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part5
import Theorems.hex_99.hex_b6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part6
import Theorems.hex_89.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part7
import Theorems.hex_ca.hex_a5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part8
import Theorems.hex_79.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part9
import Theorems.hex_49.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part10
import Theorems.hex_ee.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part11
import Theorems.hex_af.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part12
import Theorems.hex_56.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part13
import Theorems.hex_5b.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part14
import Theorems.hex_ca.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part15
import Theorems.hex_f5.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part16
import Theorems.hex_44.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part17
import Theorems.hex_d6.hex_0c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part18
import Theorems.hex_74.hex_6f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part19
import Theorems.hex_c1.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part20
import Theorems.hex_32.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part21
import Theorems.hex_17.hex_a9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part22
import Theorems.hex_00.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part23
import Theorems.hex_f5.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part24
import Theorems.hex_6d.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part25
import Theorems.hex_03.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part26
import Theorems.hex_96.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part27
import Theorems.hex_ae.hex_37.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part28
import Theorems.hex_cb.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part29
import Theorems.hex_0b.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part30
import Theorems.hex_42.hex_0c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part31
import Theorems.hex_de.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell5_coverage_part32
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-12 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  by_cases hs1 : 0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-124893 / 8750 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (22789 / 1750 : ℝ)
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part1) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs3
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part2) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs3
    ·
      by_cases hs54 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part3) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55
        ·
          by_cases hs57 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part4) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57
          ·
            by_cases hs61 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part5) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61 hs62
              ·
                by_cases hs64 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part6) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61 hs62 hs64
                ·
                  by_cases hs94 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part7) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61 hs62 hs64 hs94
                  ·
                    by_cases hs96 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part8) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61 hs62 hs64 hs94 hs96
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part9) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61 hs62 hs64 hs94 hs96
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part10) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs55 hs57 hs61
      ·
        by_cases hs150 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part11) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs150
        ·
          by_cases hs152 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
          ·
            by_cases hs153 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part12) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs150 hs152 hs153
            ·
              by_cases hs155 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part13) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs150 hs152 hs153 hs155
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part14) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs150 hs152 hs153 hs155
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part15) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54 hs150 hs152
  ·
    by_cases hs217 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
    ·
      by_cases hs218 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
      ·
        by_cases hs219 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part16) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219
        ·
          by_cases hs221 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part17) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219 hs221
          ·
            by_cases hs255 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part18) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219 hs221 hs255
            ·
              by_cases hs257 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part19) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219 hs221 hs255 hs257
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part20) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219 hs221 hs255 hs257
      ·
        by_cases hs320 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
        ·
          by_cases hs321 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part21) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320 hs321
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part22) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320 hs321
        ·
          by_cases hs376 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part23) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320 hs376
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part24) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320 hs376
    ·
      by_cases hs437 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
      ·
        by_cases hs438 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
        ·
          by_cases hs439 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part25) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438 hs439
          ·
            by_cases hs441 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part26) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438 hs439 hs441
            ·
              by_cases hs443 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part27) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438 hs439 hs441 hs443
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part28) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438 hs439 hs441 hs443
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part29) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438
      ·
        by_cases hs579 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
        ·
          by_cases hs580 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part30) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs579 hs580
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part31) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs579 hs580
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part32) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs579
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
