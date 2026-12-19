-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_original_six_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:46.355123+00:00
-- url     : https://prove2.me/submissions/db7db71d-5492-497c-b101-8e036a58956f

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
import Theorems.hex_8d.hex_04.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_0
import Theorems.hex_23.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_1
import Theorems.hex_c9.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_2
import Theorems.hex_22.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_3
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_4
import Theorems.hex_10.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_5
import Theorems.hex_6f.hex_bf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_scalar_cell_contradiction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The six original fixed comparisons cover every original low corner exponent. -/
theorem _root_.solution {s a R Q ell : ℝ}
    (hslo : (17 / 10 : ℝ) ≤ s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : (23 / 25 : ℝ) ≤ a) (hQ : 0 ≤ Q)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1)
    (hdelta : (57 / 200 : ℝ) * (s - 171 / 100) ≤ 1 - ell)
    (hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R)
    (hnecessary : ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤
      Q ^ (s + 1) / (1 - 2 * Q ^ (s + 1))) : False := by
  have hs : 1 < s := by linarith only [hslo]
  have cell0 (hlo : (17 / 10 : ℝ) ≤ s) (hhi : s ≤ (43 / 25 : ℝ)) : False := by
    have hc := corner_original_cell_0
    exact corner_scalar_cell_contradiction (hi := (43 / 25 : ℝ)) (C := (13367 / 10000 : ℝ)) (Z := (157 / 5000 : ℝ))
      (r := (129 / 5000 : ℝ)) (d := (0 / 1 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell1 (hlo : (43 / 25 : ℝ) ≤ s) (hhi : s ≤ (87 / 50 : ℝ)) : False := by
    have hc := corner_original_cell_1
    exact corner_scalar_cell_contradiction (hi := (87 / 50 : ℝ)) (C := (13429 / 10000 : ℝ)) (Z := (357 / 10000 : ℝ))
      (r := (123 / 5000 : ℝ)) (d := (57 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell2 (hlo : (87 / 50 : ℝ) ≤ s) (hhi : s ≤ (89 / 50 : ℝ)) : False := by
    have hc := corner_original_cell_2
    exact corner_scalar_cell_contradiction (hi := (89 / 50 : ℝ)) (C := (271 / 200 : ℝ)) (Z := (453 / 10000 : ℝ))
      (r := (111 / 5000 : ℝ)) (d := (171 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell3 (hlo : (89 / 50 : ℝ) ≤ s) (hhi : s ≤ (183 / 100 : ℝ)) : False := by
    have hc := corner_original_cell_3
    exact corner_scalar_cell_contradiction (hi := (183 / 100 : ℝ)) (C := (2739 / 2000 : ℝ)) (Z := (59 / 1000 : ℝ))
      (r := (49 / 2500 : ℝ)) (d := (399 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell4 (hlo : (183 / 100 : ℝ) ≤ s) (hhi : s ≤ (19 / 10 : ℝ)) : False := by
    have hc := corner_original_cell_4
    exact corner_scalar_cell_contradiction (hi := (19 / 10 : ℝ)) (C := (13887 / 10000 : ℝ)) (Z := (813 / 10000 : ℝ))
      (r := (41 / 2500 : ℝ)) (d := (171 / 5000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell5 (hlo : (19 / 10 : ℝ) ≤ s) (hhi : s ≤ (2 / 1 : ℝ)) : False := by
    have hc := corner_original_cell_5
    exact corner_scalar_cell_contradiction (hi := (2 / 1 : ℝ)) (C := (14143 / 10000 : ℝ)) (Z := (1191 / 10000 : ℝ))
      (r := (8 / 625 : ℝ)) (d := (1083 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  by_cases h0 : s ≤ (43 / 25 : ℝ)
  · exact cell0 hslo h0
  by_cases h1 : s ≤ (87 / 50 : ℝ)
  · exact cell1 (le_of_not_ge h0) h1
  by_cases h2 : s ≤ (89 / 50 : ℝ)
  · exact cell2 (le_of_not_ge h1) h2
  by_cases h3 : s ≤ (183 / 100 : ℝ)
  · exact cell3 (le_of_not_ge h2) h3
  by_cases h4 : s ≤ (19 / 10 : ℝ)
  · exact cell4 (le_of_not_ge h3) h4
  exact cell5 (le_of_not_ge h4) (by simpa only [div_one] using hs2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
