-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_row_capped_pair_transfer
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:36:27.911681+00:00
-- url     : https://prove2.me/submissions/cc525764-8860-479a-9aa2-be750b014ab9

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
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
import Theorems.hex_ca.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_oneT_uniform_scalar_envelope
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
import Theorems.hex_ac.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_pair_deficit_transfer
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Checks.HighFinal
/-- The original capped pair transfer, with all finite row and scalar-envelope hypotheses discharged. -/
theorem _root_.solution (row : Fin 6) {s x z t j b m d : ℝ}
    (hs : 1 < s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) x) (hxt : x ≤ t)
    (hj : 0 ≤ j) (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hdef : min b m * j / s ≤ d) :
    let P := parameterAt row
    let i := min (P.v : ℝ) ((P.h : ℝ) * j)
    m * (x - z) * ((P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x)) ≤
      b * ((P.L : ℝ) * (t - positiveColumnResponse s x t) +
        (1 - (P.L : ℝ)) * (1 - positiveColumnResponse s x t) + (P.D : ℝ)) + d := by
  let P := parameterAt row
  let i := min (P.v : ℝ) ((P.h : ℝ) * j)
  let Q := (P.h : ℝ) * (P.U : ℝ)
  have hP := support_parameter_domain row
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hv : (0 : ℝ) < P.v := by exact_mod_cast hP.2.2.1
  have hh : (0 : ℝ) < P.h := by exact_mod_cast hP.2.1
  have hu : (1 : ℝ) < P.U := by exact_mod_cast hP.1
  have hQ : 0 < Q := mul_pos hh (zero_lt_one.trans hu)
  have hL : (P.L : ℝ) < 1 := by exact_mod_cast hP.2.2.2.2.2.1
  have hkL : (P.k : ℝ) ≤ P.L := by exact_mod_cast hP.2.2.2.2.1
  have hkQ : (P.k : ℝ) < Q := by
    dsimp only [P, Q]
    exact_mod_cast hP.2.2.2.2.2.2.1
  have hdisc : ((P.L : ℝ) + Q - (P.k : ℝ)) ^ 2 < 4 * (Q - (P.k : ℝ)) := by
    dsimp only [P, Q]
    exact_mod_cast hP.2.2.2.2.2.2.2
  have hi : 0 ≤ i := le_min hv.le (mul_nonneg hh.le hj)
  have hiv : i ≤ (P.v : ℝ) := min_le_left _ _
  have hik : i ≤ (P.k : ℝ) := hiv.trans (by exact_mod_cast hP.2.2.2.1.le)
  have hiratio : i / Q ≤ j / s := by
    apply (div_le_div_iff₀ hQ hs0).mpr
    have hcap : i ≤ (P.h : ℝ) * j := min_le_right _ _
    have hfirst := mul_le_mul_of_nonneg_right hcap hs0.le
    have hsecond := mul_le_mul_of_nonneg_left hsU (mul_nonneg hh.le hj)
    dsimp only [Q]
    nlinarith only [hfirst, hsecond]
  have hpaid : min b m * (i / Q) ≤ d := by
    have hh' := mul_le_mul_of_nonneg_left hiratio (le_min hb hm)
    have he : min b m * (j / s) = min b m * j / s := by ring
    exact (hh'.trans_eq he).trans hdef
  have henv := oneT_uniform_scalar_envelope row hs hsU hx ⟨hi, hiv⟩ hxt
  have henv0 := oneT_uniform_scalar_envelope row hs hsU hx ⟨le_rfl, hv.le⟩ hxt
  exact oneT_pair_deficit_transfer hL hkL hi hik hQ hkQ hdisc hx hz hb hm hd hgeom hpaid
    (by convert! henv using 1 <;> simp only [P, Q])
    (by convert! henv0 using 1 <;> simp only [P, Q, sub_zero, zero_div, mul_zero, add_zero])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
