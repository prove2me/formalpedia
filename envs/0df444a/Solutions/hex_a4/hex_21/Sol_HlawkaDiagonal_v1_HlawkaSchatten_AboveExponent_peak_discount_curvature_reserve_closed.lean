-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_curvature_reserve_closed
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:56:23.279389+00:00
-- url     : https://prove2.me/submissions/97896a36-0221-409a-a1e0-66662c795b63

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
import Theorems.hex_0b.hex_a8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_PeakDiscountReserve_certificate_batch_001
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The original decimal logarithmic bound follows from an exact rational64th-power comparison. -/
private theorem peak_discount_log_bound : -Real.log (17/25:ℝ) < 39/100 := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.PeakDiscountReserve.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- One exact whole-interval bound also pays each of the original four knot guards. -/
private theorem peak_discount_power_lower_exponent : (17/25:ℝ)^(65/24:ℝ) < 293/800 := by
  have h0 : 0 ≤ (17/25:ℝ)^(65/24:ℝ) := Real.rpow_nonneg (by norm_num) _
  apply (Real.rpow_lt_rpow_iff h0 (by norm_num : (0:ℝ)≤293/800) (by norm_num : (0:ℝ)<24)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤17/25)]
  norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The reserve holds at EVERY original closed knot, including the first knot below pW. -/
theorem _root_.solution {p : ℝ} (hp0 : (65/24:ℝ) ≤ p) (hp4 : p ≤ 17/4) :
    0 < 2*(1-(17/25:ℝ)^p)-(-Real.log (17/25:ℝ))*(p-1) := by
  have hc := peak_discount_log_bound
  have hpower := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<17/25)
    (by norm_num : (17/25:ℝ)≤1) hp0
  have hb := hpower.trans_lt peak_discount_power_lower_exponent
  have hs : 0 ≤ p-1 := by linarith only [hp0]
  have hmul := mul_le_mul_of_nonneg_right hc.le hs
  nlinarith only [hb,hmul,hp4]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
