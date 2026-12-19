-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_logSlope_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:54:32.197026+00:00
-- url     : https://prove2.me/submissions/32bace6f-7442-4c9c-ada9-2777a27c3827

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Direct derivative of the SAME original exponential discount. -/
private theorem peak_discount_exp_hasDerivAt (c t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (peakDiscountExp c) (c*peakDiscountExp c t/t^2) t := by
  have hi : HasDerivAt (fun x : ℝ => 1+1/x) (-(t^2)⁻¹) t := by
    simpa only [one_div] using (hasDerivAt_inv ht).const_add 1
  have h := (hi.const_mul (-c)).exp
  convert! h using 1 <;> simp only [peakDiscountExp] <;> field_simp <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Exact beta derivative, retaining the .68-derived parameter for the later caller. -/
private theorem peak_discount_beta_hasDerivAt (c t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (peakDiscountBeta c) (-c*peakDiscountExp c t/t^2) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub (peak_discount_exp_hasDerivAt c t ht)
  convert! h using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Exact log-curvature identity; zero beta is explicitly excluded, never divided away. -/
theorem _root_.solution (c t : ℝ) (ht : t ≠ 0)
    (hbeta : peakDiscountBeta c t ≠ 0) :
    HasDerivAt (peakDiscountLogSlope c)
      (c*peakDiscountExp c t*(2*t*peakDiscountBeta c t-c)/(t^4*peakDiscountBeta c t^2)) t := by
  have hnum := (peak_discount_exp_hasDerivAt c t ht).const_mul (-c)
  have hden := ((hasDerivAt_id t).pow 2).mul (peak_discount_beta_hasDerivAt c t ht)
  have h := hnum.div hden (mul_ne_zero (pow_ne_zero 2 ht) hbeta)
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq] at h
  convert! h using 1 <;> (try dsimp only [peakDiscountLogSlope]) <;>
    field_simp [ht,hbeta] <;> (try dsimp only [peakDiscountBeta]) <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
