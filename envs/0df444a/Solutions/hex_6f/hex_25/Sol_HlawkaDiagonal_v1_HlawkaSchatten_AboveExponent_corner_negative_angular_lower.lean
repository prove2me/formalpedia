-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_negative_angular_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:42.982188+00:00
-- url     : https://prove2.me/submissions/92b63e8a-adae-43f8-9ffe-6dc193bdae40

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

/-- The original midpoint convexity lower bound, with the own length coefficient at most one. -/
theorem _root_.solution {s V t a k : ℝ} (hs : 1 ≤ s)
    (hV : 0 ≤ V) (ht : 0 ≤ t) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    k * (2 : ℝ) ^ (1 - s) * (V + a * t) ^ s ≤ k * V ^ s + t ^ s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hc := (convexOn_rpow hs).2 hV ht
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : ((V + t) / 2) ^ s ≤ (V ^ s + t ^ s) / 2 := by
    convert! hc using 1 <;> congr 1 <;> ring
  have htwo : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow (add_nonneg hV ht) (by norm_num)] at hmid
  have hmid' := (div_le_div_iff₀ htwo (by norm_num : (0 : ℝ) < 2)).mp hmid
  have hrepr : (2 : ℝ) ^ (1 - s) = 2 / (2 : ℝ) ^ s := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hconv : (2 : ℝ) ^ (1 - s) * (V + t) ^ s ≤ V ^ s + t ^ s := by
    rw [hrepr]
    apply (mul_le_mul_iff_right₀ htwo).mp
    field_simp [htwo.ne']
    nlinarith only [hmid']
  have hsmall := mul_le_mul_of_nonneg_left hconv hk.1
  have hdrop := mul_le_mul_of_nonneg_right hk.2 (Real.rpow_nonneg ht s)
  have hvt : V + a * t ≤ V + t := by
    nlinarith only [mul_le_mul_of_nonneg_right ha.2 ht]
  have hpower : (V + a * t) ^ s ≤ (V + t) ^ s :=
    Real.rpow_le_rpow (add_nonneg hV (mul_nonneg ha.1 ht)) hvt hs0
  have hweighted := mul_le_mul_of_nonneg_left hpower
    (mul_nonneg hk.1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s)).le)
  nlinarith only [hsmall, hdrop, hweighted]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
