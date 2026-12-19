-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_power_convex
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:59:35.6445+00:00
-- url     : https://prove2.me/submissions/1345ae34-700b-4739-885a-7b56e0df57ac

import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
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
import Theorems.hex_5b.hex_94.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_beta_pos
import Theorems.hex_7f.hex_58.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_c_pos
import Theorems.hex_a7.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_log_reserve
import Theorems.hex_b5.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_parameter
import Theorems.hex_47.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_logSlope_hasDerivAt
import Theorems.hex_05.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_log_hasDerivAt
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Exact derivative identities and the original closed reserve discharge log convexity. -/
private theorem peak_discount_log_convex :
    ConvexOn ℝ (Set.Icc (4/13:ℝ) (24/41))
      (fun t => Real.log (peakDiscountBeta peakDiscountC t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := peakDiscountLogSlope peakDiscountC)
    (f'' := fun t => peakDiscountC*peakDiscountExp peakDiscountC t*
      (2*t*peakDiscountBeta peakDiscountC t-peakDiscountC)/(t^4*peakDiscountBeta peakDiscountC t^2))
    (convex_Icc _ _)
  · intro t ht
    have hp := peak_discount_closed_parameter ht
    exact (peak_discount_log_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').continuousAt.continuousWithinAt
  · intro t ht
    have hp := peak_discount_closed_parameter (interior_subset ht)
    exact (peak_discount_log_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').hasDerivWithinAt
  · intro t ht
    have hp := peak_discount_closed_parameter (interior_subset ht)
    exact (peak_discount_logSlope_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').hasDerivWithinAt
  · intro t ht
    have hc := peak_discount_closed_log_reserve (interior_subset ht)
    have he : 0<peakDiscountExp peakDiscountC t := Real.exp_pos _
    exact div_nonneg (mul_nonneg (mul_nonneg peak_discount_c_pos.le he.le) hc.le)
      (mul_nonneg (pow_nonneg (peak_discount_closed_parameter (interior_subset ht)).1.le 4)
        (sq_nonneg _))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original last-column scalar bonus, INCLUDING zero angular entry, is convex in t. -/
theorem _root_.solution {Y : ℝ} (hY : 0 ≤ Y) :
    ConvexOn ℝ (Set.Icc (4/13:ℝ) (24/41))
      (fun t => peakDiscountBeta peakDiscountC t*Y^(1+t)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hm : a*x+b*y ∈ Set.Icc (4/13:ℝ) (24/41) := by
    simpa only [smul_eq_mul] using (convex_Icc (4/13:ℝ) (24/41)) hx hy ha hb hab
  have hB (z : ℝ) (hz : z ∈ Set.Icc (4/13:ℝ) (24/41)) : 0<peakDiscountBeta peakDiscountC z :=
    peak_discount_beta_pos peak_discount_c_pos (peak_discount_closed_parameter hz).1
  simp only [smul_eq_mul]
  by_cases hzero : Y=0
  · have hx1 : (1:ℝ)+x ≠ 0 := by linarith only [(peak_discount_closed_parameter hx).1]
    have hy1 : (1:ℝ)+y ≠ 0 := by linarith only [(peak_discount_closed_parameter hy).1]
    have hm1 : (1:ℝ)+(a*x+b*y) ≠ 0 := by linarith only [(peak_discount_closed_parameter hm).1]
    simp only [hzero,Real.zero_rpow hx1,Real.zero_rpow hy1,Real.zero_rpow hm1,
      mul_zero,add_zero,le_refl]
  · have hY0 : 0<Y := lt_of_le_of_ne hY (Ne.symm hzero)
    let F (t : ℝ) := Real.log (peakDiscountBeta peakDiscountC t)+(1+t)*Real.log Y
    have hj := peak_discount_log_convex.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hj
    have hlin := congrArg (fun v : ℝ => v*Real.log Y) hab
    have hinner : F (a*x+b*y) ≤ a*F x+b*F y := by
      dsimp only [F]
      nlinarith only [hj,hlin]
    have he := convexOn_exp.2 (Set.mem_univ (F x)) (Set.mem_univ (F y)) ha hb hab
    simp only [smul_eq_mul] at he
    have hfinal := (Real.exp_le_exp.mpr hinner).trans he
    have hid (z : ℝ) (hz : z ∈ Set.Icc (4/13:ℝ) (24/41)) :
        Real.exp (F z)=peakDiscountBeta peakDiscountC z*Y^(1+z) := by
      dsimp only [F]
      rw [Real.exp_add,Real.exp_log (hB z hz),Real.rpow_def_of_pos hY0]
      congr 1
      congr 1
      ring
    rw [hid _ hm,hid _ hx,hid _ hy] at hfinal
    exact hfinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
