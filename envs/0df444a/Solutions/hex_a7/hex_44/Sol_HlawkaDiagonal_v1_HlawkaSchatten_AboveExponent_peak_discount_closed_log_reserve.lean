-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_closed_log_reserve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:57:44.007634+00:00
-- url     : https://prove2.me/submissions/aad27a9d-1b38-401b-a963-39f805796a40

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
import Theorems.hex_58.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_beta_eq_power
import Theorems.hex_b5.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_parameter
import Theorems.hex_a4.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_curvature_reserve_closed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original closed-knot reserve pays the numerator of log beta's second derivative. -/
theorem _root_.solution {t : ℝ} (ht : t ∈ Set.Icc (4/13:ℝ) (24/41)) :
    0<2*t*peakDiscountBeta peakDiscountC t-peakDiscountC := by
  have hp := peak_discount_closed_parameter ht
  have h := peak_discount_curvature_reserve_closed hp.2.1 hp.2.2
  change 0<2*(1-(17/25:ℝ)^(1+1/t))-peakDiscountC*((1+1/t)-1) at h
  rw [← peak_discount_beta_eq_power] at h
  have hm := mul_pos h hp.1
  have he : (2*peakDiscountBeta peakDiscountC t-peakDiscountC*((1+1/t)-1))*t=
      2*t*peakDiscountBeta peakDiscountC t-peakDiscountC := by
    field_simp [hp.1.ne']
    ring
  rwa [he] at hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
