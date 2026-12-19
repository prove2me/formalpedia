-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_bonus_row_two_knot
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:01:12.592562+00:00
-- url     : https://prove2.me/submissions/73a0b65a-522c-4cf8-8f90-df37a9e25768

import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
import Definitions.hex_b2.hex_c4.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakBonusPayment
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
import Theorems.hex_ec.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_capped_power_exponent_convex
import Theorems.hex_74.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_power_convex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- A true actual discounted row is paid by the SAME two endpoint caps and original rational beta enclosures. -/
theorem _root_.solution {a b t0 t1 beta0 beta1 : ℝ} (Y : Fin 3 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ht0 : t0 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht1 : t1 ∈ Set.Icc (4/13:ℝ) (24/41))
    (hy : ∀ i,0 ≤ Y i)
    (hbeta0 : peakDiscountBeta peakDiscountC t0 ≤ beta0)
    (hbeta1 : peakDiscountBeta peakDiscountC t1 ≤ beta1)
    (hmass : 1 ≤ peakBonusValue Y (a*t0+b*t1) (peakDiscountBeta peakDiscountC (a*t0+b*t1))) :
    1 ≤ a*peakBonusValue Y t0 beta0+b*peakBonusValue Y t1 beta1 := by
  have hc0 := (original_capped_power_exponent_convex (hy 0) (by norm_num : (0:ℝ)<4/13)).2
    ht0.1 ht1.1 ha hb hab
  have hc1 := (original_capped_power_exponent_convex (hy 1) (by norm_num : (0:ℝ)<4/13)).2
    ht0.1 ht1.1 ha hb hab
  have hd := (peak_discount_power_convex (hy 2)).2 ht0 ht1 ha hb hab
  simp only [smul_eq_mul] at hc0 hc1 hd
  have hf0 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbeta0 (Real.rpow_nonneg (hy 2) (1+t0))) ha
  have hf1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbeta1 (Real.rpow_nonneg (hy 2) (1+t1))) hb
  dsimp only [peakBonusValue] at hmass ⊢
  nlinarith only [hmass,hc0,hc1,hd,hf0,hf1]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
