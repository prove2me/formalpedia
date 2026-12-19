-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_large_pair_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:37:53.845668+00:00
-- url     : https://prove2.me/submissions/f6b4045a-54c3-4ecc-ba21-12ce2f08e6f9

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_5f.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_le_max_endpoints_of_critical_second_positive
import Theorems.hex_0d.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_pos
import Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
import Theorems.hex_7f.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_tangent
import Theorems.hex_ee.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairReference_norm
import Theorems.hex_c4.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_base_pos
import Theorems.hex_6c.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_fixed_power_bounds
import Theorems.hex_ab.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_pos_smul
import Theorems.hex_23.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairOffNorm_rpow
import Theorems.hex_bb.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_unit_pair_chart_data
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def baseLog (a c x : ℝ) : ℝ :=
  Real.log (x + a) + x * (Real.log x - Real.log (x + c))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def baseSlope (a c x : ℝ) : ℝ :=
  1 / (x + a) + Real.log x - Real.log (x + c) + c / (x + c)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def baseSecond (a c x : ℝ) : ℝ :=
  -1 / (x + a) ^ 2 + c ^ 2 / (x * (x + c) ^ 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem baseLog_hasDerivAt {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c) :
    HasDerivAt (baseLog a c) (baseSlope a c x) x := by
  have h1 := ((hasDerivAt_id x).add_const a).log ha.ne'
  have h2 := (hasDerivAt_id x).mul
    (((hasDerivAt_id x).log hx.ne').sub (((hasDerivAt_id x).add_const c).log hc.ne'))
  convert! h1.add h2 using 1 <;> simp [baseLog, baseSlope]
  all_goals field_simp [hx.ne', ha.ne', hc.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem baseSlope_hasDerivAt {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c) :
    HasDerivAt (baseSlope a c) (baseSecond a c x) x := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).add_const a) ha.ne'
  have h2 := (hasDerivAt_id x).log hx.ne'
  have h3 := ((hasDerivAt_id x).add_const c).log hc.ne'
  have h4 := (hasDerivAt_const x c).div ((hasDerivAt_id x).add_const c) hc.ne'
  convert! ((h1.add h2).sub h3).add h4 using 1 <;> simp [baseSlope, baseSecond]
  all_goals field_simp [hx.ne', ha.ne', hc.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def angularLog (x : ℝ) : ℝ :=
  baseLog 2 (20 / 11) x - x / (x + 2) * Real.log 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def angularSlope (x : ℝ) : ℝ :=
  baseSlope 2 (20 / 11) x - 2 * Real.log 2 / (x + 2) ^ 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def angularSecond (x : ℝ) : ℝ :=
  baseSecond 2 (20 / 11) x + 4 * Real.log 2 / (x + 2) ^ 3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem angularLog_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt angularLog (angularSlope x) x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have h1 := baseLog_hasDerivAt hx ha hc
  have h2 := ((hasDerivAt_id x).div ((hasDerivAt_id x).add_const 2) ha.ne').mul_const (Real.log 2)
  convert! h1.sub h2 using 1 <;> simp [angularLog, angularSlope]
  all_goals field_simp [ha.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem angularSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt angularSlope (angularSecond x) x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have h1 := baseSlope_hasDerivAt hx ha hc
  have h2 := (hasDerivAt_const x (2 * Real.log 2)).div
    (((hasDerivAt_id x).add_const 2).pow 2) (pow_ne_zero 2 ha.ne')
  convert! h1.sub h2 using 1 <;> simp [angularSlope, angularSecond]
  all_goals field_simp [ha.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem second_nonneg_of_cross {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c)
    (hcross : x * (x + c) ^ 2 ≤ c ^ 2 * (x + a) ^ 2) :
    0 ≤ baseSecond a c x := by
  have hleft : 0 < (x + a) ^ 2 := sq_pos_of_pos ha
  have hright : 0 < x * (x + c) ^ 2 := mul_pos hx (sq_pos_of_pos hc)
  have hh : 1 / (x + a) ^ 2 ≤ c ^ 2 / (x * (x + c) ^ 2) :=
    (div_le_div_iff₀ hleft hright).2 (by simpa using hcross)
  dsimp only [baseSecond]
  rw [neg_div]
  linarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem repairSecond_nonneg {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    0 ≤ baseSecond 1 (9 / 4) x := by
  have hx0 : 0 < x := by linarith only [hx.1]
  apply second_nonneg_of_cross hx0 (by linarith) (by linarith)
  have hdiff : 0 ≤ (9 / 4 - x) * (9 / 4 + x) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
  have hmul := mul_nonneg hx0.le hdiff
  nlinarith only [hmul, sq_nonneg x]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem angularSecond_nonneg {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    0 ≤ angularSecond x := by
  have hx0 : 0 < x := by linarith only [hx.1]
  have hcross : x * (x + (20 / 11 : ℝ)) ^ 2 ≤
      (20 / 11 : ℝ) ^ 2 * (x + 2) ^ 2 := by
    have h1 : x ≤ (20 / 11 : ℝ) ^ 2 := by nlinarith only [hx.2]
    have h2 : (x + (20 / 11 : ℝ)) ^ 2 ≤ (x + 2) ^ 2 := by nlinarith only [hx.1]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hb := second_nonneg_of_cross hx0 (by linarith : 0 < x + (2 : ℝ))
    (by linarith : 0 < x + (20 / 11 : ℝ)) hcross
  have hl : 0 ≤ 4 * Real.log 2 / (x + 2) ^ 3 := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (pow_nonneg (by linarith) _)
  dsimp only [angularSecond]
  exact add_nonneg hb hl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The actual repair logarithm is convex on the full closed beta interval. -/
private theorem largePair_repair_log_convex :
    ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4))
      (fun x : ℝ => Real.log (x + 1) + x * (Real.log x - Real.log (x + 9 / 4))) := by
  change ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) (baseLog 1 (9 / 4))
  have hd {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :=
    baseLog_hasDerivAt (by linarith only [hx.1] : 0 < x)
      (by linarith only [hx.1] : 0 < x + (1 : ℝ))
      (by linarith only [hx.1] : 0 < x + (9 / 4 : ℝ))
  have hdd {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :=
    baseSlope_hasDerivAt (by linarith only [hx.1] : 0 < x)
      (by linarith only [hx.1] : 0 < x + (1 : ℝ))
      (by linarith only [hx.1] : 0 < x + (9 / 4 : ℝ))
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x hx => (hd hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hdd (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => repairSecond_nonneg (interior_subset hx))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original angular logarithm is convex on the full closed beta interval. -/
private theorem largePair_angular_log_convex :
    ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4))
      (fun x : ℝ => Real.log (x + 2) + x * (Real.log x - Real.log (x + 20 / 11)) -
        x / (x + 2) * Real.log 2) := by
  change ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) angularLog
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x hx => (angularLog_hasDerivAt (by linarith only [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (angularLog_hasDerivAt (by have := (interior_subset hx).1; linarith)).hasDerivWithinAt)
    (fun x hx => (angularSlope_hasDerivAt (by have := (interior_subset hx).1; linarith)).hasDerivWithinAt)
    (fun x hx => angularSecond_nonneg (interior_subset hx))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem fixed_rational_power_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n d : ℕ) (hd : 0 < d) (h : a ^ n < b ^ d) : a ^ ((n : ℝ) / d) < b := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) hb (Nat.cast_pos.mpr hd)).mp
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hd0, Real.rpow_natCast, Real.rpow_natCast]
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The written logarithmic tangent bounds, including explicit series remainders. -/
private theorem largePair_log_thirteen_quarters_bounds :
    (47 / 40 : ℝ) < Real.log (13 / 4 : ℝ) ∧
      Real.log (13 / 4 : ℝ) < 59 / 50 := by
  have hlo := Real.sum_range_le_log_div (x := (9 / 17 : ℝ)) (by norm_num) (by norm_num) 6
  have hhi := Real.log_div_le_sum_range_add (x := (9 / 17 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith only [hlo, hhi]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The two fixed kappa lower bounds and ratio upper bounds used at the angular endpoints. -/
private theorem largePair_angular_endpoint_parameters :
    (129 / 100 : ℝ) < (2 : ℝ) ^ (10 / 27 : ℝ) ∧
      (117 / 100 : ℝ) < (2 : ℝ) ^ (4 / 17 : ℝ) ∧
      (7 / 10 : ℝ) / (7 / 10 + 20 / 11) < 279 / 1000 ∧
      (9 / 4 : ℝ) / (9 / 4 + 20 / 11) < 554 / 1000 := by
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 129 / 100)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 27)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 117 / 100)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 17)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both original fixed angular endpoint expressions are below .95. -/
private theorem largePair_angular_fixed_endpoint_bounds :
    (27 / 10 : ℝ) * ((279 / 1000 : ℝ) / (129 / 100)) ^ (7 / 10 : ℝ) < 19 / 20 ∧
      (17 / 4 : ℝ) * ((554 / 1000 : ℝ) / (117 / 100)) ^ (9 / 4 : ℝ) < 19 / 20 := by
  constructor
  · have hh := fixed_rational_power_lt
      (by norm_num : (0 : ℝ) ≤ (279 / 1000 : ℝ) / (129 / 100))
      (by norm_num : (0 : ℝ) ≤ 19 / 54) 7 10 (by decide) (by norm_num)
    nlinarith only [hh]
  · have hh := fixed_rational_power_lt
      (by norm_num : (0 : ℝ) ≤ (554 / 1000 : ℝ) / (117 / 100))
      (by norm_num : (0 : ℝ) ≤ 19 / 85) 9 4 (by decide) (by norm_num)
    nlinarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def repairLog (x : ℝ) : ℝ :=
  Real.log (x + 1) + x * (Real.log x - Real.log (x + 9 / 4))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem repairLog_derivative_at_one :
    HasDerivAt repairLog (1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)) 1 := by
  have h1 := ((hasDerivAt_id (1 : ℝ)).add_const 1).log (by norm_num)
  have h2 := (hasDerivAt_id (1 : ℝ)).mul
    (((hasDerivAt_id (1 : ℝ)).log (by norm_num)).sub
      (((hasDerivAt_id (1 : ℝ)).add_const (9 / 4 : ℝ)).log (by norm_num)))
  convert! h1.add h2 using 1 <;> norm_num [repairLog] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem repairLog_tangent {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    repairLog 1 + (x - 1) * (1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)) ≤ repairLog x := by
  have hc : ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) repairLog := largePair_repair_log_convex
  have h1 : (1 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4) := by norm_num
  rcases lt_trichotomy x 1 with h | h | h
  · have hs := hc.slope_le_of_hasDerivAt hx h1 h repairLog_derivative_at_one
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).1 hs
    nlinarith only [hm]
  · subst x
    simp
  · have hs := hc.le_slope_of_hasDerivAt h1 hx h repairLog_derivative_at_one
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).1 hs
    nlinarith only [hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem exp_repairLog {x : ℝ} (hx : 0 < x) :
    Real.exp (repairLog x) = (1 + x) * (x / (x + 9 / 4)) ^ x := by
  have hc : 0 < x + (9 / 4 : ℝ) := by linarith
  have ha : 0 < x + 1 := by linarith
  rw [Real.rpow_def_of_pos (div_pos hx hc), Real.log_div hx.ne' hc.ne']
  dsimp only [repairLog]
  rw [Real.exp_add, Real.exp_log ha]
  congr 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original repair coefficient exceeds .61 throughout its full closed beta range. -/
private theorem largePair_repair_scalar {β : ℝ} (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) :
    (61 / 100 : ℝ) < (1 + β) * (β / (β + 9 / 4)) ^ β := by
  let slope : ℝ := 1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)
  have hs0 : 0 ≤ slope := by
    dsimp only [slope]
    linarith only [largePair_log_thirteen_quarters_bounds.2]
  have hsU : slope ≤ (1 / 50 : ℝ) := by
    dsimp only [slope]
    linarith only [largePair_log_thirteen_quarters_bounds.1]
  have ht := repairLog_tangent ⟨hβ, hβU⟩
  have hm := mul_nonneg (sub_nonneg.mpr hβ) hs0
  have hlog : repairLog 1 - 3 / 500 ≤ repairLog β := by
    change repairLog 1 + (β - 1) * slope ≤ repairLog β at ht
    nlinarith only [ht, hm, hsU]
  have hbase : Real.exp (repairLog 1) = (8 / 13 : ℝ) := by
    rw [exp_repairLog (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have he : (8 / 13 : ℝ) * Real.exp (-(3 / 500 : ℝ)) ≤ Real.exp (repairLog β) := by
    have hh := Real.exp_le_exp.mpr hlog
    rw [show repairLog 1 - 3 / 500 = repairLog 1 + (-(3 / 500 : ℝ)) by ring,
      Real.exp_add, hbase] at hh
    exact hh
  have htaylor : 1 - (3 / 500 : ℝ) ≤ Real.exp (-(3 / 500 : ℝ)) := by
    have hh := Real.add_one_le_exp (-(3 / 500 : ℝ))
    linarith only [hh]
  calc
    (61 / 100 : ℝ) < (8 / 13 : ℝ) * (1 - 3 / 500) := by norm_num
    _ ≤ (8 / 13 : ℝ) * Real.exp (-(3 / 500 : ℝ)) :=
      mul_le_mul_of_nonneg_left htaylor (by norm_num)
    _ ≤ Real.exp (repairLog β) := he
    _ = _ := exp_repairLog (by linarith only [hβ])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def highLog (β x : ℝ) : ℝ :=
  β * Real.log x - (β + 1) * Real.log (1 + x)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem highLog_hasDerivAt {β x : ℝ} (hx : 0 < x) :
    HasDerivAt (highLog β) ((β - x) / (x * (1 + x))) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hh := (((hasDerivAt_id x).log hx.ne').const_mul β).sub
    ((((hasDerivAt_id x).const_add 1).log hx1.ne').const_mul (β + 1))
  convert! hh using 1 <;> simp [highLog]
  all_goals field_simp [hx.ne', hx1.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem exp_highLog {β x : ℝ} (hx : 0 < x) :
    Real.exp (highLog β x) = (x / (1 + x)) ^ (β + 1) / x := by
  have hx1 : 0 < 1 + x := by linarith
  have he : Real.exp (highLog β x) = x ^ β / (1 + x) ^ (β + 1) := by
    dsimp only [highLog]
    rw [Real.exp_sub, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1]
    congr 1 <;> congr 1 <;> ring
  rw [he, Real.div_rpow hx.le hx1.le, Real.rpow_add_one hx.ne']
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx1 (β + 1)).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem highLog_mono {β a b : ℝ} (ha : 0 < a) (hb : b ≤ β) :
    MonotoneOn (highLog β) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x : ℝ => (β - x) / (x * (1 + x))) (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    exact (highLog_hasDerivAt (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    exact (highLog_hasDerivAt (lt_of_lt_of_le ha (interior_subset hx).1)).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Icc a b := interior_subset hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx'.1
    exact div_nonneg (sub_nonneg.mpr (hx'.2.trans hb)) (by positivity)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original high-L coefficient exceeds 122/85 on its entire closed parameter range. -/
private theorem largePair_highL_scalar {β L η : ℝ}
    (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4)
    (hη : 0 < η) (hηU : η ≤ 17 / 10)
    (hL : 4 * β / 9 ≤ L) (hLU : L ≤ 11 * β / 20) :
    (122 / 85 : ℝ) <
      (β + 4 + 2 * L) * (β + 1) * (L / (1 + L)) ^ (β + 1) / (η * L) := by
  let l : ℝ := 4 * β / 9
  have hβ0 : 0 < β := by linarith only [hβ]
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlL : l ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le hl hlL
  have hLb : L ≤ β := by nlinarith only [hLU, hβ0]
  have hmono := highLog_mono (β := β) hl hLb
  have hg : (l / (1 + l)) ^ (β + 1) / l ≤ (L / (1 + L)) ^ (β + 1) / L := by
    have hh := Real.exp_le_exp.mpr (hmono ⟨le_rfl, hlL⟩ ⟨hlL, le_rfl⟩ hlL)
    simpa only [exp_highLog hl, exp_highLog hL0] using hh
  have hc : (β + 4 + 2 * l) * (β + 1) / η ≤ (β + 4 + 2 * L) * (β + 1) / η := by
    apply (div_le_div_iff_of_pos_right hη).2
    exact mul_le_mul_of_nonneg_right (by linarith only [hlL]) (by linarith only [hβ0])
  have hprod := mul_le_mul hc hg
    (div_nonneg (Real.rpow_nonneg (by positivity) _) hl.le)
    (div_nonneg (by positivity) hη.le)
  have hq : 0 < β / (β + 9 / 4) := div_pos hβ0 (by linarith)
  have heq : l / (1 + l) = β / (β + 9 / 4) := by
    dsimp only [l]
    field_simp
    <;> ring
  have hfirst : 4 * (β + 1) * (β / (β + 9 / 4)) ^ β / η ≤
      ((β + 4 + 2 * l) * (β + 1) / η) * ((l / (1 + l)) ^ (β + 1) / l) := by
    rw [heq, Real.rpow_add_one hq.ne']
    apply (div_le_iff₀ hη).2
    have hh : 4 * (1 + l) ≤ β + 4 + 2 * l := by dsimp only [l]; linarith only [hβ0]
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (by linarith only [hβ0] : 0 ≤ β + 1) (Real.rpow_nonneg hq.le β))
    have hident : β / (β + 9 / 4) = l / (1 + l) := heq.symm
    rw [hident] at hm ⊢
    field_simp [hη.ne', hl.ne', (show 1 + l ≠ 0 by linarith only [hl])]
    nlinarith only [hh, hm]
  have hscalar := largePair_repair_scalar hβ hβU
  have hstrict : (122 / 85 : ℝ) < 4 * (β + 1) * (β / (β + 9 / 4)) ^ β / η := by
    apply (lt_div_iff₀ hη).2
    nlinarith only [hscalar, hηU]
  apply hstrict.trans_le (hfirst.trans ?_)
  convert! hprod using 1 <;> field_simp [hη.ne', hL0.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem inverse_power_tangent {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    1 - β * a ≤ (1 + a) ^ (-β) := by
  have hu : 0 < 1 + a := by linarith
  have hl := Real.log_le_sub_one_of_pos hu
  have hm := mul_le_mul_of_nonneg_left hl hβ
  have he : Real.exp (-β * a) ≤ (1 + a) ^ (-β) := by
    rw [Real.rpow_def_of_pos hu]
    apply Real.exp_le_exp.mpr
    nlinarith only [hm]
  have ht := Real.add_one_le_exp (-β * a)
  linarith only [he, ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem computed_nu_lower {β L a κ : ℝ}
    (hβ : 0 ≤ β) (hL : 0 < L) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hν : (L / (κ * (1 + a + L))) ^ (β + 1) < 1) :
    ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 + a) ^ (-β) ≤
      (1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) /
        (1 - (L / (κ * (1 + a + L))) ^ (β + 1)) := by
  have hu : 0 < 1 + a := by linarith
  have hl1 : 0 < 1 + L := by linarith
  have huL : 0 < 1 + a + L := by linarith
  have hden : κ * (1 + a + L) ≤ κ * (1 + a) * (1 + L) := by
    have hh := mul_nonneg ha hL.le
    have hb : 1 + a + L ≤ (1 + a) * (1 + L) := by nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_left hb hκ.le
    nlinarith only [hm]
  have hbase : (L / (1 + L)) / (κ * (1 + a)) ≤ L / (κ * (1 + a + L)) := by
    have hh := div_le_div_of_nonneg_left hL.le (mul_pos hκ huL) hden
    convert! hh using 1 <;> field_simp [hl1.ne', hu.ne', hκ.ne'] <;> ring
  have hp := Real.rpow_le_rpow
    (div_nonneg (div_nonneg hL.le hl1.le) (mul_pos hκ hu).le) hbase (by linarith : 0 ≤ β + 1)
  have hm := mul_le_mul_of_nonneg_left hp hu.le
  have he : (1 + a) * ((L / (1 + L)) / (κ * (1 + a))) ^ (β + 1) =
      ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 + a) ^ (-β) := by
    rw [Real.div_rpow (div_nonneg hL.le hl1.le) (mul_pos hκ hu).le,
      Real.mul_rpow hκ.le hu.le, Real.rpow_add_one hu.ne', Real.rpow_neg hu.le]
    field_simp [hu.ne', (Real.rpow_pos_of_pos hκ (β + 1)).ne',
      (Real.rpow_pos_of_pos hu β).ne']
  rw [he] at hm
  have hn0 : 0 ≤ (L / (κ * (1 + a + L))) ^ (β + 1) := Real.rpow_nonneg (by positivity) _
  have hprod : 0 ≤ (1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) := mul_nonneg hu.le hn0
  apply hm.trans
  apply (le_div_iff₀ (sub_pos.mpr hν)).2
  nlinarith only [mul_nonneg hprod hn0]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The high-L repair holds for the original computed nu and all original closed scalar guards. -/
private theorem largePair_highL_repair {β M L a κ : ℝ}
    (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hκ : 0 < κ) (hκU : κ ^ (β + 1) ≤ 17 / 10)
    (hL : 4 * β / 9 ≤ L) (hLU : L ≤ 11 * β / 20)
    (hν : (L / (κ * (1 + a + L))) ^ (β + 1) < 1) :
    (122 / 85 : ℝ) * L * (1 - β * a) ≤
      (β + 4 + M + 2 * L) * (β + 1) *
        ((1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) /
          (1 - (L / (κ * (1 + a + L))) ^ (β + 1))) := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hL0 : 0 < L := by nlinarith only [hL, hβ0]
  let ν : ℝ := (L / (κ * (1 + a + L))) ^ (β + 1)
  let y : ℝ := (1 + a) * ν / (1 - ν)
  have hy0 : 0 ≤ y := by
    dsimp only [y, ν]
    exact div_nonneg (mul_nonneg (by linarith only [ha]) (Real.rpow_nonneg (by positivity) _))
      (sub_pos.mpr hν).le
  change (122 / 85 : ℝ) * L * (1 - β * a) ≤ (β + 4 + M + 2 * L) * (β + 1) * y
  have hc0 : 0 ≤ (β + 4 + 2 * L) * (β + 1) := by positivity
  have hMterm : 0 ≤ M * (β + 1) * y := by positivity
  by_cases ht : 0 ≤ 1 - β * a
  · have hlow := computed_nu_lower hβ0.le hL0 ha hκ hν
    have hinv := inverse_power_tangent hβ0.le ha
    have hconst : 0 ≤ (L / (1 + L)) ^ (β + 1) / κ ^ (β + 1) := by positivity
    have hytan : ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 - β * a) ≤ y :=
      (mul_le_mul_of_nonneg_left hinv hconst).trans hlow
    have hscalar := largePair_highL_scalar hβ hβU (Real.rpow_pos_of_pos hκ _) hκU hL hLU
    have hc : (122 / 85 : ℝ) * L <
        (β + 4 + 2 * L) * (β + 1) * (L / (1 + L)) ^ (β + 1) / κ ^ (β + 1) := by
      apply (lt_div_iff₀ (Real.rpow_pos_of_pos hκ _)).2
      have hh := (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hκ _) hL0)).1 hscalar
      nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_right hc.le ht
    have hy := mul_le_mul_of_nonneg_left hytan hc0
    simp only [div_eq_mul_inv] at hm hy
    nlinarith only [hm, hy, hMterm]
  · have hneg : (122 / 85 : ℝ) * L * (1 - β * a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge ht)
    exact hneg.trans (by positivity)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
private theorem hasDerivAt_largePairB {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairB p)
      (-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)) T := by
  have h := ((hasDerivAt_const T (1 : ℝ)).sub
    ((hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne'))).rpow_const
      (p := 1 / p) (Or.inl (largePair_base_pos hp hT hT1).ne')
  dsimp only [Pi.sub_apply, id_eq] at h
  convert! h using 1
  field_simp [hp.ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- Logarithmic differentiation retains the exact factor a=T^p/(1-T^p). -/
private theorem largePairB_log_derivative {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    T * deriv (largePairB p) T = -(T ^ p / (1 - T ^ p)) * largePairB p T := by
  have hb := largePair_base_pos hp hT hT1
  have hbpow : (1 - T ^ p) ^ (1 / p - 1) = largePairB p T / (1 - T ^ p) := by
    rw [Real.rpow_sub hb, Real.rpow_one]
    rfl
  have hTpow : T * T ^ (p - 1) = T ^ p := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairB hp hT hT1).deriv, hbpow]
  calc
    T * (-T ^ (p - 1) * (largePairB p T / (1 - T ^ p))) =
        -(T * T ^ (p - 1)) * (largePairB p T / (1 - T ^ p)) := by ring
    _ = _ := by rw [hTpow]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original endpoint constants for kappa and eta hold on the entire closed exponent range. -/
private theorem largePair_kappa_eta_bounds {p : ℝ} (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) :
    (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 / p) ∧
      2 / (2 : ℝ) ^ (1 / p) ≤ 17 / 10 := by
  have hp0 : 0 < p := by linarith
  have hfixed : (20 / 17 : ℝ) < (2 : ℝ) ^ (4 / 17 : ℝ) := by
    apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 20 / 17)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 17)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  have hrec : (4 / 17 : ℝ) ≤ 1 / p := by
    apply (le_div_iff₀ hp0).2
    linarith only [hpU]
  have hlow : (20 / 17 : ℝ) ≤ (2 : ℝ) ^ (1 / p) :=
    hfixed.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrec)
  constructor
  · linarith only [hlow]
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).2
    nlinarith only [hlow]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- This lower bound on L0 is independent of the reference normalization. -/
private theorem largePairL0_lower {p T c : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    c / p ≤ (1 - c * largePairB p T) / T ^ p := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hT p)).2
  have hh := mul_le_mul_of_nonneg_left (largePairB_tangent hp hT hT1) hc
  have he : c * (1 - T ^ p / p) = c - (c / p) * T ^ p := by ring
  rw [he] at hh
  linarith only [hh, hc1]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- On the full endpoint interval the logarithmic base drift is strictly below beta. -/
private theorem largePair_base_drift_lt_beta {p T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hT : 0 < T) (hTU : T ≤ 7 / 10) :
    T ^ p / (1 - T ^ p) < p - 2 := by
  have hp0 : 0 < p := by linarith
  have hpow0 := Real.rpow_le_rpow hT.le hTU hp0.le
  have hpow1 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1) hp
  have hpow : T ^ p < 2 / 5 := hpow0.trans_lt (hpow1.trans_lt largePair_fixed_power_bounds.1)
  have hb : 0 < 1 - T ^ p := by linarith
  have ha : T ^ p / (1 - T ^ p) < (2 / 3 : ℝ) := by
    apply (div_lt_iff₀ hb).2
    linarith only [hpow]
  linarith only [ha, hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original uniform lower bound b(Q)>.96 includes the lower closed exponent endpoint. -/
private theorem largePairB_at_three_tenths {p : ℝ} (hp : (27 / 10 : ℝ) ≤ p) :
    (24 / 25 : ℝ) < largePairB p (3 / 10) := by
  have hp0 : 0 < p := by linarith
  have hpow0 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) ≤ 1) hp
  have hpow : (3 / 10 : ℝ) ^ p < 1 / 25 :=
    hpow0.trans_lt largePair_fixed_power_bounds.2.1
  have hbase : 0 < 1 - (3 / 10 : ℝ) ^ p := by linarith
  have hbase1 : 1 - (3 / 10 : ℝ) ^ p ≤ 1 :=
    sub_le_self _ (Real.rpow_nonneg (by norm_num) p)
  have hrec : 1 / p ≤ (1 : ℝ) := (div_le_one hp0).2 (by linarith)
  have hh := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hrec
  rw [Real.rpow_one] at hh
  exact lt_of_lt_of_le (by linarith only [hpow]) hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem inverse_power_tangent_local_reference {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a * u ≤ (1 + u) ^ (-a) := by
  have hb : 0 < 1 + u := by linarith
  have hd : 0 < 1 + a * u := by nlinarith only [mul_nonneg ha hu]
  have hc := rpow_one_add_le_one_add_mul_self (by linarith : -(1 : ℝ) ≤ u) ha ha1
  have hpow : 0 < (1 + u) ^ a := Real.rpow_pos_of_pos hb a
  have hi : 1 / (1 + a * u) ≤ 1 / (1 + u) ^ a :=
    one_div_le_one_div_of_le hpow hc
  have hlo : 1 - a * u ≤ 1 / (1 + a * u) := by
    apply (le_div_iff₀ hd).2
    nlinarith only [sq_nonneg (a * u)]
  rw [Real.rpow_neg hb.le]
  simpa only [one_div] using hlo.trans hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original two reference tangents, uniformly for every 0<=j<=p. -/
private theorem largePair_reference_tangent {p r j : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hj : 0 ≤ j) (hjp : j ≤ p) :
    p * (1 - ((1 + 2 * r ^ p) ^ (-1 / p)) ^ j) ≤ 2 * j * r ^ p := by
  have hu : 0 ≤ 2 * r ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg hr p)
  have hb : 0 < 1 + 2 * r ^ p := by linarith
  have hh := inverse_power_tangent_local_reference hu (div_nonneg hj hp.le) ((div_le_one hp).2 hjp)
  have he : -1 / p * j = -(j / p) := by ring
  rw [← he, Real.rpow_mul hb.le] at hh
  have hm := mul_le_mul_of_nonneg_left hh hp.le
  have hjprod : p * (j / p) = j := mul_div_cancel₀ _ hp.ne'
  have heq : p * (1 - j / p * (2 * r ^ p)) = p - 2 * j * r ^ p := by
    calc
      _ = p - 2 * (p * (j / p)) * r ^ p := by ring
      _ = _ := by rw [hjprod]
  rw [heq] at hm
  linarith only [hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem hasDerivAt_largePairV {p r T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairV p r)
      (-(1 + T ^ p / (1 - T ^ p)) * largePairV p r T / T) T := by
  have hb := hasDerivAt_largePairB hp hT hT1
  have hrel := largePairB_log_derivative hp hT hT1
  rw [hb.deriv] at hrel
  have hh := (hb.mul_const r).div (hasDerivAt_id T) hT.ne'
  convert! hh using 1
  dsimp [largePairV]
  field_simp [hT.ne']
  rw [show (1 - p) / p = 1 / p - 1 by field_simp [hp.ne']]
  nlinarith only [congrArg (fun z : ℝ => r * z) hrel]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem hasDerivAt_largePairD {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairD p r κ)
      ((1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T / T) T := by
  have hh := (hasDerivAt_const T (1 : ℝ)).sub
    ((hasDerivAt_largePairV (r := r) hp hT hT1).const_mul κ)
  convert! hh using 1 <;> (try dsimp [largePairD]) <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem largePairD_log_derivative {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairD p r κ) T / largePairD p r κ T = largePairL p r κ T := by
  have hb := largePairB_pos hp hT hT1
  have hpB := largePairB_rpow hp hT hT1
  have hbpred : largePairB p T ^ (p - 1) * largePairB p T = 1 - T ^ p := by
    rw [← Real.rpow_add_one hb.ne']
    convert! hpB using 1 <;> congr 1 <;> ring
  have hbpow : 0 < largePairB p T ^ (p - 1) := Real.rpow_pos_of_pos hb _
  rw [(hasDerivAt_largePairD hp hT hT1).deriv]
  unfold largePairL largePairV
  have hbase : 1 - T ^ p ≠ 0 := by rw [← hbpred]; exact mul_ne_zero hbpow.ne' hb.ne'
  field_simp [hT.ne', hd.ne', hbase, hbpow.ne']
  nlinarith only [congrArg (fun z : ℝ => κ * r * z) hbpred]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private noncomputable def largePairN (p r C T : ℝ) : ℝ :=
  T * deriv (largePairH p r C) T / largePairH p r C T
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private noncomputable def largePairM (p r C κ T : ℝ) : ℝ :=
  T * deriv (largePairR p r C κ) T / largePairR p r C κ T
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Differentiating the actual forward response uses no derivative hypothesis. -/
private theorem hasDerivAt_largePairH {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairH p r C)
      (((-C ^ (p - 1) *
          (-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1) + r ^ (p - 1))) * T ^ p -
          (1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T)) *
            (p * T ^ (p - 1))) / (T ^ p) ^ 2) T := by
  have hb := hasDerivAt_largePairB hp hT hT1
  have hnum := (hasDerivAt_const T (1 : ℝ)).sub
    ((hb.add ((hasDerivAt_id T).const_mul (r ^ (p - 1)))).const_mul (C ^ (p - 1)))
  have hden := (hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne')
  have hh := hnum.div hden (Real.rpow_pos_of_pos hT p).ne'
  convert! hh using 1 <;> (try dsimp [largePairH]) <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Differentiating the actual reverse response retains every signed parameter. -/
private theorem hasDerivAt_largePairR {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairR p r C κ)
      (((-C * ((-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)) *
          (p - 1) * largePairB p T ^ (p - 1 - 1)) -
          κ * r * C * ((p - 1) * T ^ (p - 1 - 1))) * T ^ p -
          (1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1)) *
            (p * T ^ (p - 1))) / (T ^ p) ^ 2) T := by
  have hb := (hasDerivAt_largePairB hp hT hT1).rpow_const
    (p := p - 1) (Or.inl (largePairB_pos hp hT hT1).ne')
  have hs := (hasDerivAt_id T).rpow_const (p := p - 1) (Or.inl hT.ne')
  have hnum := ((hasDerivAt_const T (1 : ℝ)).sub (hb.const_mul C)).sub
    (hs.const_mul (κ * r * C))
  have hden := (hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne')
  have hh := hnum.div hden (Real.rpow_pos_of_pos hT p).ne'
  convert! hh using 1 <;> (try dsimp [largePairR]) <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem quotient_weighted_cancel {p T P Q f df : ℝ}
    (hT : T ≠ 0) (hQ : Q ≠ 0) (hP : P = T * Q) :
    p * (f / P) + T * ((df * P - f * (p * Q)) / P ^ 2) = T * df / P := by
  rw [hP]
  field_simp [hT, hQ]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem complementary_inverse_power {p T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    (1 - T ^ p) ^ (1 / p - 1) = largePairB p T ^ (1 - p) := by
  have hbase : 0 < 1 - T ^ p := sub_pos.mpr (Real.rpow_lt_one hT.le hT1 hp)
  unfold largePairB
  rw [← Real.rpow_mul hbase.le]
  congr 1
  field_simp [hp.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The forward weighted derivative identity has all differentiations discharged. -/
private theorem largePairH_weighted_derivative {p r C T : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hT : 0 < T) (hT1 : T < 1) :
    p * largePairH p r C T + T * deriv (largePairH p r C) T =
      C ^ (p - 1) * (largePairB p T ^ (1 - p) - (r / T) ^ (p - 1)) := by
  have hQ : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairH hp hT hT1).deriv, largePairH]
  rw [quotient_weighted_cancel hT.ne' hQ.ne' hTP]
  rw [complementary_inverse_power hp hT hT1, Real.div_rpow hr hT.le, hTP]
  field_simp [hT.ne', hQ.ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The reverse weighted derivative identity retains the same actual reference parameters. -/
private theorem largePairR_weighted_derivative {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    p * largePairR p r C κ T + T * deriv (largePairR p r C κ) T =
      (p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T) := by
  have hQ : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have hb := largePairB_pos hp hT hT1
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hBT : largePairB p T ^ (1 - p) * largePairB p T ^ (p - 1 - 1) =
      (largePairB p T)⁻¹ := by
    rw [← Real.rpow_add hb]
    convert! Real.rpow_neg_one (largePairB p T) using 1 <;> congr 1 <;> ring
  have hTpred : T * T ^ (p - 1 - 1) = T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairR hp hT hT1).deriv, largePairR]
  rw [quotient_weighted_cancel hT.ne' hQ.ne' hTP]
  rw [complementary_inverse_power hp hT hT1]
  have he : T *
      (-C * ((-T ^ (p - 1) * largePairB p T ^ (1 - p)) *
          (p - 1) * largePairB p T ^ (p - 1 - 1)) -
        κ * r * C * ((p - 1) * T ^ (p - 1 - 1))) =
      T ^ p * ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) := by
    calc
      _ = (p - 1) * C *
          (T * T ^ (p - 1) * (largePairB p T ^ (1 - p) *
            largePairB p T ^ (p - 1 - 1)) - κ * r * (T * T ^ (p - 1 - 1))) := by ring
      _ = (p - 1) * C * (T ^ p * (largePairB p T)⁻¹ - κ * r * T ^ (p - 1)) := by
        rw [hBT, hTpred, ← hTP]
      _ = _ := by rw [hTP]; field_simp [hT.ne']
  rw [he]
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hT p).ne'
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual N satisfies the first normalized logarithmic identity. -/
private theorem largePairN_identity {p r C T : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) :
    p + largePairN p r C T =
      C ^ (p - 1) * (largePairB p T ^ (1 - p) - (r / T) ^ (p - 1)) /
        largePairH p r C T := by
  have hh := largePairH_weighted_derivative (r := r) (C := C) hp hr hT hT1
  unfold largePairN
  apply (eq_div_iff hH).2
  field_simp [hH]
  nlinarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual M satisfies the second normalized logarithmic identity. -/
private theorem largePairM_identity {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hR : largePairR p r C κ T ≠ 0) :
    p + largePairM p r C κ T =
      ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) / largePairR p r C κ T := by
  have hh := largePairR_weighted_derivative (r := r) (C := C) (κ := κ) hp hT hT1
  unfold largePairM
  apply (eq_div_iff hR).2
  rw [add_mul, div_mul_cancel₀ _ hR]
  exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem reciprocal_tangent {b : ℝ} (hb : 0 < b) : 2 - b ≤ b⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ hb).2
  nlinarith only [sq_nonneg (b - 1)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem reverse_base_tangent {p b : ℝ} (hp : 2 ≤ p) (hb : 0 < b) :
    p ≤ b ^ (p - 1) + (p - 1) * b⁻¹ := by
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1 : ℝ) ≤ b - 1 by linarith) (show 1 ≤ p - 1 by linarith)
  rw [show 1 + (b - 1) = b by ring] at hh
  have hmul := mul_le_mul_of_nonneg_left (reciprocal_tangent hb) (by linarith : 0 ≤ p - 1)
  nlinarith only [hh, hmul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem reverse_derivative_numerator {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    T ^ p * (T * deriv (largePairR p r C κ) T) =
      C * (largePairB p T ^ (p - 1) + (p - 1) * (largePairB p T)⁻¹ +
        κ * r * T ^ (p - 1)) - p := by
  have hb := largePairB_pos hp hT hT1
  have hP := (Real.rpow_pos_of_pos hT p).ne'
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hbpred : largePairB p T ^ (p - 1) * largePairB p T = 1 - T ^ p := by
    rw [← Real.rpow_add_one hb.ne']
    convert! largePairB_rpow hp hT hT1 using 1 <;> congr 1 <;> ring
  have hbase : T ^ p * (largePairB p T)⁻¹ =
      (largePairB p T)⁻¹ - largePairB p T ^ (p - 1) := by
    apply (mul_right_cancel₀ hb.ne')
    simp only [sub_mul, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
    nlinarith only [hbpred]
  have hnorm : T ^ p * largePairR p r C κ T =
      1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1) := by
    unfold largePairR
    exact mul_div_cancel₀ _ hP
  have hh := congrArg (fun z : ℝ => T ^ p * z)
    (largePairR_weighted_derivative (r := r) (C := C) (κ := κ) hp hT hT1)
  have he : T ^ p * ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) =
      (p - 1) * C * (T ^ p * (largePairB p T)⁻¹ - κ * r * T ^ (p - 1)) := by
    rw [hTP]
    field_simp [hT.ne']
    <;> ring
  rw [he, hbase] at hh
  have hh' : p * (T ^ p * largePairR p r C κ T) +
      T ^ p * (T * deriv (largePairR p r C κ) T) =
      (p - 1) * C * ((largePairB p T)⁻¹ - largePairB p T ^ (p - 1) -
        κ * r * T ^ (p - 1)) := by nlinarith only [hh]
  rw [hnorm] at hh'
  nlinarith only [hh']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The reverse response is nondecreasing under its original reference and Q guard. -/
private theorem largePairR_deriv_nonneg {p r C κ Q T : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1)) :
    0 ≤ deriv (largePairR p r C κ) T := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ p - 1 := by linarith
  have hbase := mul_le_mul_of_nonneg_left
    (reverse_base_tangent hp (largePairB_pos hp0 hT hT1)) hC
  have hpower := Real.rpow_le_rpow hQ hQT hs
  have hTguard : 2 * r ^ (p - 1) ≤ κ * C * T ^ (p - 1) :=
    hguard.trans (mul_le_mul_of_nonneg_left hpower (mul_nonneg hκ hC))
  have hterm := mul_le_mul_of_nonneg_left hTguard hr
  have hprev : r ^ (p - 1) * r = r ^ p := by
    rw [← Real.rpow_add_one' hr (show p - 1 + 1 ≠ 0 by linarith)]
    congr 1
    ring
  have hreserve := largePair_reference_tangent (j := 1) hp0 hr (by norm_num) (by linarith)
  rw [Real.rpow_one, ← hCeq] at hreserve
  have hnum := reverse_derivative_numerator (r := r) (C := C) (κ := κ) hp0 hT hT1
  have hpos : 0 < T ^ p * T := mul_pos (Real.rpow_pos_of_pos hT p) hT
  have hprod : 0 ≤ (T ^ p * T) * deriv (largePairR p r C κ) T := by
    nlinarith only [hbase, hterm, hprev, hreserve, hnum]
  exact nonneg_of_mul_nonneg_right hprod hpos
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem actualL_nonneg {p r κ T : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hκ : 0 < κ) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    0 ≤ largePairL p r κ T := by
  have hb := largePairB_pos hp hT hT1
  unfold largePairL
  exact div_nonneg (mul_nonneg hκ.le hr)
    (mul_pos (mul_pos hT (Real.rpow_pos_of_pos hb _)) hd).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual coordinate v is determined by the actual logarithmic denominator slope. -/
private theorem largePairV_of_L {p r κ T : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hκ : 0 < κ) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    largePairV p r T = largePairL p r κ T /
      (κ * (1 + T ^ p / (1 - T ^ p) + largePairL p r κ T)) := by
  have hL := actualL_nonneg hp hr hκ hT hT1 hd
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hsum : 0 < 1 + T ^ p / (1 - T ^ p) + largePairL p r κ T := by linarith
  have hh := largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd
  rw [(hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1).deriv] at hh
  have he : (1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T /
      largePairD p r κ T = largePairL p r κ T := by
    convert! hh using 1 <;> field_simp [hT.ne'] <;> ring
  have hm := (div_eq_iff hd.ne').1 he
  dsimp only [largePairD] at hm
  apply (eq_div_iff (mul_pos hκ hsum).ne').2
  nlinarith only [hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem kappa_pred_power {p κ : ℝ} (hp : 0 < p)
    (hκeq : κ = (2 : ℝ) ^ (1 / p)) : κ ^ (p - 1) = 2 / κ := by
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hpw : κ ^ p = (2 : ℝ) := by
    rw [hκeq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp.ne', Real.rpow_one]
  apply (eq_div_iff hκ.ne').2
  rw [← Real.rpow_add_one hκ.ne', show p - 1 + 1 = p by ring]
  exact hpw
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original high-L critical repair has no independent slope, power or derivative premise. -/
private theorem largePair_actual_highL_repair {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hR : 0 < largePairR p r C κ T) (hd : 0 < largePairD p r κ T)
    (hL : 4 * (p - 2) / 9 ≤ largePairL p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20) :
    (122 / 85 : ℝ) * largePairL p r κ T * (1 - (p - 2) * (T ^ p / (1 - T ^ p))) ≤
      (p + 2 + largePairM p r C κ T + 2 * largePairL p r κ T) * (p - 1) *
        ((1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
          (1 - largePairV p r T ^ (p - 1))) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hκ1 : 1 ≤ κ := by linarith only [hbounds.1]
  have hderiv := largePairR_deriv_nonneg (p := p) (r := r) (C := C) (κ := κ) (Q := Q)
    (by linarith only [hp])
    hr hC hκ.le hCeq hQ hT hT1 hQT hguard
  have hM : 0 ≤ largePairM p r C κ T := by
    unfold largePairM
    exact div_nonneg (mul_nonneg hT.le hderiv) hR.le
  have hv0 : 0 ≤ largePairV p r T := by
    unfold largePairV
    exact div_nonneg (mul_nonneg (largePairB_pos hp0 hT hT1).le hr) hT.le
  have hkv : κ * largePairV p r T < 1 := by
    dsimp only [largePairD] at hd
    linarith only [hd]
  have hv1 : largePairV p r T < 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hκ1) hv0
    nlinarith only [hh, hkv]
  have hn : largePairV p r T ^ (p - 1) < 1 :=
    Real.rpow_lt_one hv0 hv1 (by linarith only [hp])
  have hv := largePairV_of_L hp0 hr hκ hT hT1 hd
  have hpred : p - 2 + 1 = p - 1 := by ring
  have hkpow : κ ^ (p - 2 + 1) ≤ (17 / 10 : ℝ) := by
    rw [hpred, kappa_pred_power hp0 hκeq]
    exact hbounds.2
  have hh := largePair_highL_repair (β := p - 2) (L := largePairL p r κ T)
    (M := largePairM p r C κ T)
    (a := T ^ p / (1 - T ^ p)) (κ := κ)
    (by linarith only [hp] : (7 / 10 : ℝ) ≤ p - 2)
    (by linarith only [hpU] : p - 2 ≤ 9 / 4) hM ha hκ hkpow hL hLU
    (by rw [hpred, ← hv]; exact hn)
  rw [← hv] at hh
  convert! hh using 1 <;> simp only [hpred] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem contDiffAt_B (n : ℕ) {p T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairB p) T := by
  have ht : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hb : 1 - T ^ p ≠ 0 := (sub_pos.mpr (Real.rpow_lt_one hT.le hT1 hp)).ne'
  have hh : ContDiffAt ℝ n (fun t : ℝ => (1 - t ^ p) ^ (1 / p)) T :=
    ((contDiffAt_const (c := (1 : ℝ))).sub ht).rpow_const_of_ne hb
  convert! hh using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every finite regularity order holds for the actual forward response on 0<T<1. -/
private theorem contDiffAt_largePairH (n : ℕ) {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairH p r C) T := by
  have hb := contDiffAt_B n hp hT hT1
  have hline : ContDiffAt ℝ n (fun t : ℝ => r ^ (p - 1) * t) T :=
    (contDiffAt_const (c := r ^ (p - 1))).mul contDiffAt_id
  have hnum := (contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := C ^ (p - 1))).mul (hb.add hline))
  have hden : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  convert! hnum.div hden (Real.rpow_pos_of_pos hT p).ne' using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every finite regularity order holds for the actual reverse response on 0<T<1. -/
private theorem contDiffAt_largePairR (n : ℕ) {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairR p r C κ) T := by
  have hb : ContDiffAt ℝ n (fun t : ℝ => largePairB p t ^ (p - 1)) T :=
    (contDiffAt_B n hp hT hT1).rpow_const_of_ne
    (largePairB_pos hp hT hT1).ne'
  have ht : ContDiffAt ℝ n (fun t : ℝ => t ^ (p - 1)) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hnum := ((contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := C)).mul hb)).sub ((contDiffAt_const (c := κ * r * C)).mul ht)
  have hden : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  convert! hnum.div hden (Real.rpow_pos_of_pos hT p).ne' using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual denominator is smooth wherever the chart is positive. -/
private theorem contDiffAt_largePairD (n : ℕ) {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairD p r κ) T := by
  have hv := ((contDiffAt_B n hp hT hT1).mul (contDiffAt_const (c := r))).div contDiffAt_id hT.ne'
  have hh := (contDiffAt_const (c := (1 : ℝ))).sub ((contDiffAt_const (c := κ)).mul hv)
  convert! hh using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual forward logarithmic slope is differentiable; no derivative oracle is needed. -/
private theorem differentiableAt_largePairN {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hH : largePairH p r C T ≠ 0) :
    DifferentiableAt ℝ (largePairN p r C) T := by
  have hh : ContDiffAt ℝ 1 (deriv (largePairH p r C)) T :=
    (contDiffAt_largePairH 2 hp hT hT1).derivWithin (by norm_num)
  have hnum := contDiffAt_id.mul hh
  have hquot := hnum.div (contDiffAt_largePairH 1 hp hT hT1) hH
  convert! hquot.differentiableAt_one using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual reverse logarithmic slope is differentiable at every nonzero response. -/
private theorem differentiableAt_largePairM {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hR : largePairR p r C κ T ≠ 0) :
    DifferentiableAt ℝ (largePairM p r C κ) T := by
  have hh : ContDiffAt ℝ 1 (deriv (largePairR p r C κ)) T :=
    (contDiffAt_largePairR 2 hp hT hT1).derivWithin (by norm_num)
  have hnum := contDiffAt_id.mul hh
  have hquot := hnum.div (contDiffAt_largePairR 1 hp hT hT1) hR
  convert! hquot.differentiableAt_one using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual denominator logarithmic slope is differentiable at every nonzero denominator. -/
private theorem differentiableAt_largePairL {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hd : largePairD p r κ T ≠ 0) :
    DifferentiableAt ℝ (largePairL p r κ) T := by
  have hb : ContDiffAt ℝ 1 (fun t : ℝ => largePairB p t ^ (p - 1)) T :=
    (contDiffAt_B 1 hp hT hT1).rpow_const_of_ne
    (largePairB_pos hp hT hT1).ne'
  have hden := (contDiffAt_id.mul hb).mul (contDiffAt_largePairD 1 (r := r) (κ := κ) hp hT hT1)
  have hn : T * largePairB p T ^ (p - 1) * largePairD p r κ T ≠ 0 :=
    mul_ne_zero (mul_ne_zero hT.ne' (Real.rpow_pos_of_pos (largePairB_pos hp hT hT1) _).ne') hd
  have hh := (contDiffAt_const (c := κ * r)).div hden hn
  convert! hh.differentiableAt_one using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem reciprocal_product_rule {t S d n ds dd a s L : ℝ}
    (ht : t ≠ 0) (hS : S ≠ 0) (hd : d ≠ 0) (hL : L = n / (t * S * d))
    (hds : t * ds = -s * a * S) (hdd : t * dd = L * d) :
    t * ((0 * (t * S * d) - n * ((1 * S + t * ds) * d + t * S * dd)) /
      (t * S * d) ^ 2) = L * (s * a - 1 - L) := by
  have heS : ds = (-s * a * S) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hds)
  have hed : dd = (L * d) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  rw [heS, hed, hL]
  field_simp [ht, hS, hd]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original logarithmic ODE holds for L defined from the actual chart functions. -/
private theorem largePairL_differential {p r κ T : ℝ} (hp : 0 < p)
    (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairL p r κ) T =
      largePairL p r κ T *
        ((p - 1) * (T ^ p / (1 - T ^ p)) - 1 - largePairL p r κ T) := by
  let b := largePairB p T
  let db := -T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)
  let ds := db * (p - 1) * b ^ (p - 1 - 1)
  let dd := (1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T / T
  have hb : 0 < b := largePairB_pos hp hT hT1
  have hS : 0 < b ^ (p - 1) := Real.rpow_pos_of_pos hb _
  have hB := hasDerivAt_largePairB hp hT hT1
  have hpow := hB.rpow_const (p := p - 1) (Or.inl hb.ne')
  have hD := hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1
  have hden := ((hasDerivAt_id T).mul hpow).mul hD
  have hn := (hasDerivAt_const T (κ * r)).div hden (mul_ne_zero (mul_ne_zero hT.ne' hS.ne') hd.ne')
  have hderiv : deriv (largePairL p r κ) T =
      (0 * (T * b ^ (p - 1) * largePairD p r κ T) -
        κ * r * ((1 * b ^ (p - 1) + T * ds) * largePairD p r κ T +
          T * b ^ (p - 1) * dd)) / (T * b ^ (p - 1) * largePairD p r κ T) ^ 2 := by
    convert! hn.deriv using 1 <;> dsimp [largePairL, b, db, ds, dd, id_eq]
  have hblog := largePairB_log_derivative hp hT hT1
  rw [hB.deriv] at hblog
  have hds : T * ds = -(p - 1) * (T ^ p / (1 - T ^ p)) * b ^ (p - 1) := by
    dsimp only [ds]
    calc
      T * (db * (p - 1) * b ^ (p - 1 - 1)) =
          (p - 1) * b ^ (p - 1 - 1) * (T * db) := by ring
      _ = (p - 1) * b ^ (p - 1 - 1) * (-(T ^ p / (1 - T ^ p)) * b) := by
        rw [show T * db = -(T ^ p / (1 - T ^ p)) * b from hblog]
      _ = -(p - 1) * (T ^ p / (1 - T ^ p)) * (b ^ (p - 1 - 1) * b) := by ring
      _ = _ := by
        rw [← Real.rpow_add_one hb.ne', show p - 1 - 1 + 1 = p - 1 by ring]
  have hdd : T * dd = largePairL p r κ T * largePairD p r κ T := by
    have he := largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd
    rw [hD.deriv] at he
    exact (div_eq_iff hd.ne').1 he
  rw [hderiv]
  exact reciprocal_product_rule hT.ne' hS.ne' hd.ne' rfl hds hdd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
private theorem reverse_log_algebra {t b d R db dd dR A p M L a : ℝ}
    (ht : t ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0)
    (hdb : t * db = -a * b) (hdd : t * dd = L * d) (hdR : t * dR = M * R)
    (hM : p + M = A * (d / b) / R) :
    t * (((A * ((dd * b - d * db) / b ^ 2)) * R - (A * (d / b)) * dR) / R ^ 2) =
      (p + M) * (a + L - M) := by
  have hedb : db = (-a * b) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdb)
  have hedd : dd = (L * d) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  have hedR : dR = (M * R) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdR)
  rw [hedb, hedd, hedR, hM]
  field_simp [ht, hb, hR]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
private theorem reverse_slope_expression {p r C κ t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (ht1 : t < 1) (hR : largePairR p r C κ t ≠ 0) :
    largePairM p r C κ t =
      ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t - p := by
  have hh := largePairM_identity (r := r) (C := C) (κ := κ) hp ht ht1 hR
  have hb := largePairB_pos hp ht ht1
  have he : ((p - 1) * C * ((largePairB p t)⁻¹ - κ * r / t)) / largePairR p r C κ t =
      ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t := by
    unfold largePairD largePairV
    field_simp [ht.ne', hb.ne', hR]
    <;> ring
  rw [he] at hh
  linarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
/-- The original ODE for M holds with the actual chart and reverse support response. -/
private theorem largePairM_differential {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hd : 0 < largePairD p r κ T) (hR : largePairR p r C κ T ≠ 0) :
    T * deriv (largePairM p r C κ) T =
      (p + largePairM p r C κ T) *
        (T ^ p / (1 - T ^ p) + largePairL p r κ T - largePairM p r C κ T) := by
  have hb := largePairB_pos hp hT hT1
  have hB := (hasDerivAt_largePairB hp hT hT1).differentiableAt.hasDerivAt
  have hD := (hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1).differentiableAt.hasDerivAt
  have hRR := (hasDerivAt_largePairR (r := r) (C := C) (κ := κ) hp hT hT1).differentiableAt.hasDerivAt
  let f : ℝ → ℝ := fun t =>
    ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t - p
  have hf := (((hD.div hB hb.ne').const_mul ((p - 1) * C)).div hRR hR).sub_const p
  change HasDerivAt f _ T at hf
  have hne : ∀ᶠ t in 𝓝 T, largePairR p r C κ t ≠ 0 :=
    hRR.continuousAt.eventually (eventually_ne_nhds hR)
  have he : largePairM p r C κ =ᶠ[𝓝 T] f := by
    filter_upwards [Ioo_mem_nhds hT hT1, hne] with t ht hRt
    exact reverse_slope_expression (r := r) (C := C) (κ := κ) hp ht.1 ht.2 hRt
  have hdf : deriv (largePairM p r C κ) T = deriv f T := he.deriv_eq
  rw [hdf, hf.deriv]
  have hdb := largePairB_log_derivative hp hT hT1
  have hdd : T * deriv (largePairD p r κ) T =
      largePairL p r κ T * largePairD p r κ T :=
    (div_eq_iff hd.ne').1 (largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd)
  have hdR : T * deriv (largePairR p r C κ) T =
      largePairM p r C κ T * largePairR p r C κ T := by
    unfold largePairM
    rw [div_mul_cancel₀ _ hR]
  have hM : p + largePairM p r C κ T =
      ((p - 1) * C * (largePairD p r κ T / largePairB p T)) / largePairR p r C κ T := by
    have hh := reverse_slope_expression (r := r) (C := C) (κ := κ) hp hT hT1 hR
    linarith only [hh]
  convert! reverse_log_algebra hT.ne' hb.ne' hR hdb hdd hdR hM using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
private theorem forward_log_algebra {t Z ν H dZ dν dH A p N s a : ℝ}
    (ht : t ≠ 0) (hH : H ≠ 0) (hν : 1 - ν ≠ 0)
    (hZ : t * dZ = s * a * Z) (hdν : t * dν = -s * (1 + a) * ν)
    (hdH : t * dH = N * H) (hN : p + N = A * (Z * (1 - ν)) / H) :
    t * (((A * (dZ * (1 - ν) + Z * -dν)) * H -
      (A * (Z * (1 - ν))) * dH) / H ^ 2) =
      (p + N) * (s * a + s * (1 + a) * ν / (1 - ν) - N) := by
  have heZ : dZ = (s * a * Z) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hZ)
  have heν : dν = (-s * (1 + a) * ν) / t :=
    (eq_div_iff ht).2 (by simpa [mul_comm] using hdν)
  have heH : dH = (N * H) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdH)
  rw [heZ, heν, heH, hN]
  field_simp [ht, hH, hν]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
private theorem forward_slope_expression {p r C t : ℝ}
    (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (ht1 : t < 1)
    (hH : largePairH p r C t ≠ 0) :
    largePairN p r C t =
      C ^ (p - 1) * (largePairB p t ^ (1 - p) *
        (1 - largePairV p r t ^ (p - 1))) / largePairH p r C t - p := by
  have hb := largePairB_pos hp ht ht1
  have hv : largePairV p r t = largePairB p t * (r / t) := by
    unfold largePairV
    ring
  have hcancel : largePairB p t ^ (1 - p) * largePairV p r t ^ (p - 1) =
      (r / t) ^ (p - 1) := by
    rw [hv, Real.mul_rpow hb.le (div_pos hr ht).le, ← mul_assoc, ← Real.rpow_add hb]
    rw [show 1 - p + (p - 1) = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
  have hh := largePairN_identity (r := r) (C := C) hp hr.le ht ht1 hH
  rw [← hcancel] at hh
  have he : C ^ (p - 1) *
      (largePairB p t ^ (1 - p) -
        largePairB p t ^ (1 - p) * largePairV p r t ^ (p - 1)) =
      C ^ (p - 1) * (largePairB p t ^ (1 - p) *
        (1 - largePairV p r t ^ (p - 1))) := by ring
  rw [he] at hh
  linarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
/-- The original N ODE follows from the actual forward response and coordinate functions. -/
private theorem largePairN_differential {p r C T : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hν : largePairV p r T ^ (p - 1) ≠ 1) :
    T * deriv (largePairN p r C) T =
      (p + largePairN p r C T) *
        ((p - 1) * (T ^ p / (1 - T ^ p)) +
          (p - 1) * (1 + T ^ p / (1 - T ^ p)) *
            largePairV p r T ^ (p - 1) / (1 - largePairV p r T ^ (p - 1)) -
          largePairN p r C T) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hb := largePairB_pos hp0 hT hT1
  have hv : 0 < largePairV p r T := div_pos (mul_pos hb hr) hT
  have hB := (hasDerivAt_largePairB hp0 hT hT1).differentiableAt.hasDerivAt
  have hV := (hasDerivAt_largePairV (r := r) hp0 hT hT1).differentiableAt.hasDerivAt
  have hHH := (hasDerivAt_largePairH (r := r) (C := C) hp0 hT hT1).differentiableAt.hasDerivAt
  have hZ := hB.rpow_const (p := 1 - p) (Or.inl hb.ne')
  have hνd := hV.rpow_const (p := p - 1) (Or.inl hv.ne')
  let f : ℝ → ℝ := fun t => C ^ (p - 1) *
    (largePairB p t ^ (1 - p) * (1 - largePairV p r t ^ (p - 1))) /
      largePairH p r C t - p
  have hf := (((hZ.mul ((hasDerivAt_const T (1 : ℝ)).sub hνd)).const_mul
    (C ^ (p - 1))).div hHH hH).sub_const p
  change HasDerivAt f _ T at hf
  have hne : ∀ᶠ t in 𝓝 T, largePairH p r C t ≠ 0 :=
    hHH.continuousAt.eventually (eventually_ne_nhds hH)
  have he : largePairN p r C =ᶠ[𝓝 T] f := by
    filter_upwards [Ioo_mem_nhds hT hT1, hne] with t ht hHt
    exact forward_slope_expression hp0 hr ht.1 ht.2 hHt
  have hdf : deriv (largePairN p r C) T = deriv f T := he.deriv_eq
  have hdb := largePairB_log_derivative hp0 hT hT1
  have hdv : T * deriv (largePairV p r) T =
      -(1 + T ^ p / (1 - T ^ p)) * largePairV p r T := by
    rw [(hasDerivAt_largePairV (r := r) hp0 hT hT1).deriv]
    field_simp [hT.ne']
  have hdz : T * (deriv (largePairB p) T * (1 - p) *
      largePairB p T ^ (1 - p - 1)) =
      (p - 1) * (T ^ p / (1 - T ^ p)) * largePairB p T ^ (1 - p) := by
    calc
      _ = (1 - p) * largePairB p T ^ (1 - p - 1) *
          (T * deriv (largePairB p) T) := by ring
      _ = (1 - p) * largePairB p T ^ (1 - p - 1) *
          (-(T ^ p / (1 - T ^ p)) * largePairB p T) := by rw [hdb]
      _ = (p - 1) * (T ^ p / (1 - T ^ p)) *
          (largePairB p T ^ (1 - p - 1) * largePairB p T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hb.ne', show 1 - p - 1 + 1 = 1 - p by ring]
  have hdν : T * (deriv (largePairV p r) T * (p - 1) *
      largePairV p r T ^ (p - 1 - 1)) =
      -(p - 1) * (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) := by
    calc
      _ = (p - 1) * largePairV p r T ^ (p - 1 - 1) *
          (T * deriv (largePairV p r) T) := by ring
      _ = (p - 1) * largePairV p r T ^ (p - 1 - 1) *
          (-(1 + T ^ p / (1 - T ^ p)) * largePairV p r T) := by rw [hdv]
      _ = -(p - 1) * (1 + T ^ p / (1 - T ^ p)) *
          (largePairV p r T ^ (p - 1 - 1) * largePairV p r T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hv.ne', show p - 1 - 1 + 1 = p - 1 by ring]
  have hdH : T * deriv (largePairH p r C) T =
      largePairN p r C T * largePairH p r C T := by
    unfold largePairN
    rw [div_mul_cancel₀ _ hH]
  have hN : p + largePairN p r C T = C ^ (p - 1) *
      (largePairB p T ^ (1 - p) * (1 - largePairV p r T ^ (p - 1))) /
        largePairH p r C T := by
    have hh := forward_slope_expression hp0 hr hT hT1 hH
    linarith only [hh]
  rw [hdf, hf.deriv]
  convert! forward_log_algebra hT.ne' hH (sub_ne_zero.mpr (Ne.symm hν)) hdz hdν hdH hN using 1 <;>
    simp only [Pi.sub_apply, Pi.mul_apply] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Completing the square at a zero of the logarithmic derivative. -/
private theorem largePair_critical_expansion {β N M L a y : ℝ}
    (hcritical : 2 * N = M + 2 * L - β) :
    2 * (β + 2 + N) * ((β + 1) * a + (β + 1) * y - N) -
        (β + 2 + M) * (a + L - M) - 2 * L * ((β + 1) * a - 1 - L) =
      (M + β - 3 * L) ^ 2 / 2 +
        (2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2) +
        ((β + 2) ^ 2 - 2 + β * M) * a +
        (β + 4 + M + 2 * L) * (β + 1) * y := by
  have hN : N = (M + 2 * L - β) / 2 := by linarith only [hcritical]
  rw [hN]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem largePair_low_quadratic {β L : ℝ} (hβ : 0 < β)
    (hL : 0 ≤ L) (hLu : L ≤ 4 * β / 9) :
    0 < 2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2 := by
  have hh := mul_nonneg hL (sub_nonneg.mpr hLu)
  nlinarith only [hh, hLu, hβ]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The negative part of the critical quadratic has the original rational repair constant. -/
private theorem largePair_critical_quadratic_repair {β L : ℝ}
    (hβ : 0 < β) (hβu : β ≤ 9 / 4) (hL : 0 ≤ L) (hLu : L ≤ 11 * β / 20) :
    -(122 / 85 : ℝ) * L < 2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2 := by
  by_cases hL0 : L = 0
  · subst L
    nlinarith only [hβ]
  have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hLL := mul_nonneg hL (sub_nonneg.mpr hLu)
  have hβL := mul_nonneg hL (sub_nonneg.mpr hβu)
  have hδ : 0 < (87 / 29920 : ℝ) * L := mul_pos (by norm_num) hLp
  nlinarith only [hLu, hLL, hβL, hδ]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original scalar repair rules out a nonpositive critical-point second derivative. -/
private theorem largePair_critical_positive {β M L a y : ℝ}
    (hβ : 0 < β) (hβu : β ≤ 9 / 4) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hLu : L ≤ 11 * β / 20) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hrepair : 4 * β / 9 ≤ L →
      (122 / 85 : ℝ) * L * (1 - β * a) ≤
        (β + 4 + M + 2 * L) * (β + 1) * y) :
    0 < (M + β - 3 * L) ^ 2 / 2 +
      (2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2) +
      ((β + 2) ^ 2 - 2 + β * M) * a +
      (β + 4 + M + 2 * L) * (β + 1) * y := by
  have hsq : 0 ≤ (M + β - 3 * L) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have hβM := mul_nonneg hβ.le hM
  have hco : 0 ≤ (β + 2) ^ 2 - 2 + β * M := by nlinarith only [hβM, hβ]
  have hY : 0 ≤ (β + 4 + M + 2 * L) * (β + 1) * y := by positivity
  by_cases hlow : L ≤ 4 * β / 9
  · have hq := largePair_low_quadratic hβ hL hlow
    have hA := mul_nonneg hco ha
    linarith only [hsq, hq, hA, hY]
  have hq := largePair_critical_quadratic_repair hβ hβu hL hLu
  have hr := hrepair (le_of_lt (lt_of_not_ge hlow))
  have hLL := mul_nonneg hβ.le (sub_nonneg.mpr hLu)
  have hcoef : 0 ≤ (β + 2) ^ 2 - 2 + β * M - (122 / 85 : ℝ) * L * β := by
    nlinarith only [hLL, hβM, sq_nonneg β, hβ]
  have hA := mul_nonneg hcoef ha
  nlinarith only [hsq, hq, hr, hA]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private noncomputable def largePairF (p r C κ T : ℝ) : ℝ :=
  p - 2 + 2 * largePairN p r C T - largePairM p r C κ T - 2 * largePairL p r κ T
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem hasDerivAt_F {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : largePairD p r κ T ≠ 0) :
    HasDerivAt (largePairF p r C κ)
      (2 * deriv (largePairN p r C) T - deriv (largePairM p r C κ) T -
        2 * deriv (largePairL p r κ) T) T := by
  have hn := (differentiableAt_largePairN hp hT hT1 hH).hasDerivAt
  have hm := (differentiableAt_largePairM hp hT hT1 hR).hasDerivAt
  have hl := (differentiableAt_largePairL hp hT hT1 hd).hasDerivAt
  have hh := (((hasDerivAt_const T (p - 2)).add (hn.const_mul 2)).sub hm).sub (hl.const_mul 2)
  convert! hh using 1 <;> simp [largePairF] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original F differential is paid for the actual response functions. -/
private theorem largePairF_differential {p r C κ T : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : 0 < largePairD p r κ T) (hν : largePairV p r T ^ (p - 1) ≠ 1) :
    T * deriv (largePairF p r C κ) T =
      2 * (p + largePairN p r C T) *
        ((p - 1) * (T ^ p / (1 - T ^ p)) +
          (p - 1) * (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
            (1 - largePairV p r T ^ (p - 1)) - largePairN p r C T) -
      (p + largePairM p r C κ T) *
        (T ^ p / (1 - T ^ p) + largePairL p r κ T - largePairM p r C κ T) -
      2 * largePairL p r κ T *
        ((p - 1) * (T ^ p / (1 - T ^ p)) - 1 - largePairL p r κ T) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hn := largePairN_differential (C := C) hp hr hT hT1 hH hν
  have hm := largePairM_differential (C := C) hp0 hT hT1 hd hR
  have hl := largePairL_differential hp0 hT hT1 hd
  have hh := hasDerivAt_F hp0 hT hT1 hH hR hd.ne'
  rw [hh.deriv]
  calc
    _ = 2 * (T * deriv (largePairN p r C) T) -
        T * deriv (largePairM p r C κ) T - 2 * (T * deriv (largePairL p r κ) T) := by ring
    _ = _ := by rw [hn, hm, hl]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every zero of the actual logarithmic slope has positive derivative under the original guards. -/
private theorem largePairF_deriv_pos_of_zero {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20)
    (hzero : largePairF p r C κ T = 0) :
    0 < T * deriv (largePairF p r C κ) T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have hb := largePairB_pos hp0 hT hT1
  have hL0 : 0 ≤ largePairL p r κ T := by
    unfold largePairL
    exact div_nonneg (mul_nonneg hκ.le hr.le)
      (mul_pos (mul_pos hT (Real.rpow_pos_of_pos hb _)) hd).le
  have hderiv := largePairR_deriv_nonneg (p := p) (r := r) (C := C) (κ := κ) (Q := Q)
    (by linarith only [hp]) hr.le hC hκ.le hCeq hQ hT hT1 hQT hguard
  have hM0 : 0 ≤ largePairM p r C κ T := by
    unfold largePairM
    exact div_nonneg (mul_nonneg hT.le hderiv) hR.le
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hv0 : 0 ≤ largePairV p r T := by
    unfold largePairV
    exact div_nonneg (mul_nonneg hb.le hr.le) hT.le
  have hκ1 : 1 ≤ κ := by
    have hh := (largePair_kappa_eta_bounds hp hpU).1
    rw [← hκeq] at hh
    linarith only [hh]
  have hv1 : largePairV p r T < 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hκ1) hv0
    have hkv : κ * largePairV p r T < 1 := by
      dsimp only [largePairD] at hd
      linarith only [hd]
    nlinarith only [hmul, hkv]
  have hν : largePairV p r T ^ (p - 1) < 1 :=
    Real.rpow_lt_one hv0 hv1 (by linarith only [hp])
  let y : ℝ := (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
    (1 - largePairV p r T ^ (p - 1))
  have hy : 0 ≤ y := by
    exact div_nonneg (mul_nonneg (by linarith only [ha]) (Real.rpow_nonneg hv0 _))
      (sub_pos.mpr hν).le
  have hrepair : 4 * (p - 2) / 9 ≤ largePairL p r κ T →
      (122 / 85 : ℝ) * largePairL p r κ T * (1 - (p - 2) * (T ^ p / (1 - T ^ p))) ≤
        (p - 2 + 4 + largePairM p r C κ T + 2 * largePairL p r κ T) * (p - 2 + 1) * y := by
    intro hlarge
    have hh := largePair_actual_highL_repair hp hpU hr.le hCeq hκeq hQ hT hT1 hQT
      hguard hR hd hlarge hLU
    convert! hh using 1 <;> dsimp only [y] <;> ring
  have hpos := largePair_critical_positive (β := p - 2)
    (M := largePairM p r C κ T) (L := largePairL p r κ T)
    (a := T ^ p / (1 - T ^ p)) (y := y)
    (by linarith only [hp]) (by linarith only [hpU]) hM0 hL0 hLU ha hy hrepair
  have hcritical : 2 * largePairN p r C T =
      largePairM p r C κ T + 2 * largePairL p r κ T - (p - 2) := by
    dsimp only [largePairF] at hzero
    linarith only [hzero]
  have hexpand := largePair_critical_expansion (a := T ^ p / (1 - T ^ p)) (y := y) hcritical
  have hdiff := largePairF_differential (C := C) (κ := κ)
    (by linarith only [hp]) hr hT hT1 hH.ne' hR.ne' hd (ne_of_lt hν)
  dsimp only [y] at hpos hexpand
  simp only [div_eq_mul_inv] at hpos hexpand hdiff
  nlinarith only [hpos, hexpand, hdiff]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual endpoint function has every finite smoothness order on its positive chart. -/
private theorem contDiffAt_largePairK1 (n : ℕ) {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hR : largePairR p r C κ T ≠ 0) (hd : largePairD p r κ T ≠ 0) :
    ContDiffAt ℝ n (largePairK1 p r C κ) T := by
  have hP : ContDiffAt ℝ n (fun t : ℝ => t ^ (p - 2)) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hH := contDiffAt_largePairH n (r := r) (C := C) hp hT hT1
  have hRR := contDiffAt_largePairR n (r := r) (C := C) (κ := κ) hp hT hT1
  have hD := contDiffAt_largePairD n (r := r) (κ := κ) hp hT hT1
  have hh := (hP.mul (hH.pow 2)).div (hRR.mul (hD.pow 2))
    (mul_ne_zero hR (pow_ne_zero 2 hd))
  convert! hh using 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- On the original positive chart the endpoint function is strictly positive. -/
private theorem largePairK1_pos {p r C κ T : ℝ} (hT : 0 < T)
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T) : 0 < largePairK1 p r C κ T := by
  unfold largePairK1
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hT _) (sq_pos_of_pos hH))
    (mul_pos hR (sq_pos_of_pos hd))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem weighted_product_quotient {t P H R d β dP dH dR dd N M L : ℝ}
    (ht : t ≠ 0) (hR : R ≠ 0) (hd : d ≠ 0)
    (hP : t * dP = β * P) (hH : t * dH = N * H)
    (hRR : t * dR = M * R) (hdd : t * dd = L * d) :
    t * (((dP * H ^ 2 + P * (2 * H * dH)) * (R * d ^ 2) -
      P * H ^ 2 * (dR * d ^ 2 + R * (2 * d * dd))) / (R * d ^ 2) ^ 2) =
      (P * H ^ 2 / (R * d ^ 2)) * (β + 2 * N - M - 2 * L) := by
  have heP : dP = β * P / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hP)
  have heH : dH = N * H / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hH)
  have heR : dR = M * R / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hRR)
  have hed : dd = L * d / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  rw [heP, heH, heR, hed]
  field_simp [ht, hR, hd]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original logarithmic derivative identity uses only the actual responses and slopes. -/
private theorem largePairK1_weighted_derivative {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairK1 p r C κ) T =
      largePairK1 p r C κ T * largePairF p r C κ T := by
  have hP := (hasDerivAt_id T).rpow_const (p := p - 2) (Or.inl hT.ne')
  have hHH := (contDiffAt_largePairH 1 (r := r) (C := C) hp hT hT1).differentiableAt_one.hasDerivAt
  have hRR := (contDiffAt_largePairR 1 (r := r) (C := C) (κ := κ) hp hT hT1).differentiableAt_one.hasDerivAt
  have hD := (contDiffAt_largePairD 1 (r := r) (κ := κ) hp hT hT1).differentiableAt_one.hasDerivAt
  have hK := (hP.mul (hHH.pow 2)).div (hRR.mul (hD.pow 2))
    (mul_ne_zero hR (pow_ne_zero 2 hd.ne'))
  change HasDerivAt (largePairK1 p r C κ) _ T at hK
  have hPP : T * ((p - 2) * T ^ (p - 2 - 1)) = (p - 2) * T ^ (p - 2) := by
    calc
      _ = (p - 2) * (T ^ (p - 2 - 1) * T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hT.ne', show p - 2 - 1 + 1 = p - 2 by ring]
  have hNN : T * deriv (largePairH p r C) T = largePairN p r C T * largePairH p r C T := by
    unfold largePairN
    rw [div_mul_cancel₀ _ hH]
  have hMM : T * deriv (largePairR p r C κ) T = largePairM p r C κ T * largePairR p r C κ T := by
    unfold largePairM
    rw [div_mul_cancel₀ _ hR]
  have hLL : T * deriv (largePairD p r κ) T = largePairL p r κ T * largePairD p r κ T :=
    (div_eq_iff hd.ne').1 (largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd)
  rw [hK.deriv]
  dsimp only [largePairK1, largePairF]
  convert! weighted_product_quotient hT.ne' hR hd.ne' hPP hNN hMM hLL using 1 <;>
    simp only [Pi.mul_apply, Pi.pow_apply, pow_one, id_eq] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology
/-- Every actual interior critical point has positive second derivative under the original guards. -/
private theorem largePairK1_second_pos_at_critical {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20)
    (hzero : deriv (largePairK1 p r C κ) T = 0) :
    0 < deriv (deriv (largePairK1 p r C κ)) T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hKpos := largePairK1_pos hT hH hR hd
  have hFzero : largePairF p r C κ T = 0 := by
    have hh := largePairK1_weighted_derivative hp0 hT hT1 hH.ne' hR.ne' hd
    rw [hzero, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hKpos.ne'
  have hFpositive := largePairF_deriv_pos_of_zero hp hpU hr hCeq hκeq hQ hT hT1 hQT
    hguard hH hR hd hLU hFzero
  have hFp : 0 < deriv (largePairF p r C κ) T := pos_of_mul_pos_right hFpositive hT.le
  have hHcont := (contDiffAt_largePairH 1 (r := r) (C := C) hp0 hT hT1).continuousAt
  have hRcont := (contDiffAt_largePairR 1 (r := r) (C := C) (κ := κ) hp0 hT hT1).continuousAt
  have hDcont := (contDiffAt_largePairD 1 (r := r) (κ := κ) hp0 hT hT1).continuousAt
  have hHne : ∀ᶠ t in 𝓝 T, largePairH p r C t ≠ 0 :=
    hHcont.eventually (eventually_ne_nhds hH.ne')
  have hRne : ∀ᶠ t in 𝓝 T, largePairR p r C κ t ≠ 0 :=
    hRcont.eventually (eventually_ne_nhds hR.ne')
  have hDpos : ∀ᶠ t in 𝓝 T, 0 < largePairD p r κ t :=
    hDcont.eventually (Ioi_mem_nhds hd)
  have he : (fun t : ℝ => t * deriv (largePairK1 p r C κ) t) =ᶠ[𝓝 T]
      (fun t : ℝ => largePairK1 p r C κ t * largePairF p r C κ t) := by
    filter_upwards [Ioo_mem_nhds hT hT1, hHne, hRne, hDpos] with t ht hHt hRt hdt
    exact largePairK1_weighted_derivative hp0 ht.1 ht.2 hHt hRt hdt
  have hKc2 := contDiffAt_largePairK1 2 (r := r) (C := C) (κ := κ) hp0 hT hT1 hR.ne' hd.ne'
  have hKdiff := (hKc2.differentiableAt (by norm_num)).hasDerivAt
  have hKdc1 : ContDiffAt ℝ 1 (deriv (largePairK1 p r C κ)) T :=
    hKc2.derivWithin (by norm_num)
  have hKddiff := hKdc1.differentiableAt_one.hasDerivAt
  have hn := differentiableAt_largePairN hp0 hT hT1 hH.ne'
  have hm := differentiableAt_largePairM hp0 hT hT1 hR.ne'
  have hl := differentiableAt_largePairL hp0 hT hT1 hd.ne'
  have hFdiff := (((differentiableAt_const (c := p - 2)).add
    ((differentiableAt_const (c := (2 : ℝ))).mul hn)).sub hm).sub
      ((differentiableAt_const (c := (2 : ℝ))).mul hl)
  change DifferentiableAt ℝ (largePairF p r C κ) T at hFdiff
  have hleft := (hasDerivAt_id T).mul hKddiff
  change HasDerivAt (fun t : ℝ => t * deriv (largePairK1 p r C κ) t) _ T at hleft
  have hright := hKdiff.mul hFdiff.hasDerivAt
  change HasDerivAt (fun t : ℝ => largePairK1 p r C κ t * largePairF p r C κ t) _ T at hright
  have he' := he.deriv_eq
  rw [hleft.deriv, hright.deriv] at he'
  simp only [hzero, hFzero, one_mul, mul_zero, zero_mul, zero_add, id_eq] at he'
  have hprod : 0 < T * deriv (deriv (largePairK1 p r C κ)) T := by
    rw [he']
    exact mul_pos hKpos hFp
  exact pos_of_mul_pos_right hprod hT.le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- No reverse-response positivity or monotonicity oracle is needed away from Q. -/
private theorem largePairR_uniform {p r C κ Q V T : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hQ : 0 < Q) (hV1 : V < 1) (hQT : Q ≤ T) (hTV : T ≤ V)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hRQ : 0 < largePairR p r C κ Q) :
    largePairR p r C κ Q ≤ largePairR p r C κ T ∧ 0 < largePairR p r C κ T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hdiff {x : ℝ} (hx : x ∈ Icc Q V) : DifferentiableAt ℝ (largePairR p r C κ) x :=
    (hasDerivAt_largePairR (r := r) (C := C) (κ := κ) hp0
      (lt_of_lt_of_le hQ hx.1) (lt_of_le_of_lt hx.2 hV1)).differentiableAt
  have hm : MonotoneOn (largePairR p r C κ) (Icc Q V) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc Q V)
      (fun x hx => (hdiff hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff (interior_subset hx)).differentiableWithinAt)
    intro x hx
    have hh := interior_subset hx
    exact largePairR_deriv_nonneg hp hr hC hκ hCeq hQ.le
      (lt_of_lt_of_le hQ hh.1) (lt_of_le_of_lt hh.2 hV1) hh.1 hguard
  have hh := hm ⟨le_rfl, hQT.trans hTV⟩ ⟨hQT, hTV⟩ hQT
  exact ⟨hh, lt_of_lt_of_le hRQ hh⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem product_deriv_nonneg {p x : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hx : 0 < x) (hxU : x ≤ 7 / 10) :
    0 ≤ deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
  have hp0 : 0 < p := by linarith only [hp]
  have hx1 : x < 1 := by linarith only [hxU]
  have hb := largePairB_pos hp0 hx hx1
  have hd := ((hasDerivAt_id x).rpow_const (p := p - 2) (Or.inl hx.ne')).mul
    (hasDerivAt_largePairB hp0 hx hx1)
  simp only [id_eq, one_mul] at hd
  change HasDerivAt (fun t : ℝ => t ^ (p - 2) * largePairB p t) _ x at hd
  have hw : x * x ^ (p - 2 - 1) = x ^ (p - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hbder := largePairB_log_derivative hp0 hx hx1
  have he : x * deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x =
      (p - 2 - x ^ p / (1 - x ^ p)) * (x ^ (p - 2) * largePairB p x) := by
    rw [hd.deriv]
    calc
      _ = (p - 2) * (x * x ^ (p - 2 - 1)) * largePairB p x +
          x ^ (p - 2) * (x * deriv (largePairB p) x) := by
            rw [(hasDerivAt_largePairB hp0 hx hx1).deriv]
            ring
      _ = _ := by rw [hw, hbder]; ring
  have ha := largePair_base_drift_lt_beta hp hx hxU
  have hn : 0 ≤ x * deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
    rw [he]
    exact mul_nonneg (by linarith only [ha])
      (mul_nonneg (Real.rpow_nonneg hx.le _) hb.le)
  exact nonneg_of_mul_nonneg_right hn hx
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original Q angular ratio bounds its actual value at every point of the closed chart. -/
private theorem largePair_angular_ratio_uniform {p r T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    (r / T) ^ (p - 2) / largePairB p T ≤
      (r / (3 / 10 : ℝ)) ^ (p - 2) / largePairB p (3 / 10) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hdiff {x : ℝ} (hx : x ∈ Icc (3 / 10 : ℝ) T) :
      DifferentiableAt ℝ (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    have hx1 : x < 1 := by linarith only [hx.2, hTU]
    exact (((hasDerivAt_id x).rpow_const (p := p - 2) (Or.inl hx0.ne')).mul
      (hasDerivAt_largePairB hp0 hx0 hx1)).differentiableAt
  have hm : MonotoneOn (fun t : ℝ => t ^ (p - 2) * largePairB p t) (Icc (3 / 10 : ℝ) T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hdiff hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff (interior_subset hx)).differentiableWithinAt)
    intro x hx
    have hh := interior_subset hx
    exact product_deriv_nonneg hp (by linarith only [hh.1]) (hh.2.trans hTU)
  have hprod := hm ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [Real.div_rpow hr hT0.le, Real.div_rpow hr hQ.le, div_div, div_div]
  apply (div_le_div_iff₀
    (mul_pos (Real.rpow_pos_of_pos hT0 _) (largePairB_pos hp0 hT0 hT1))
    (mul_pos (Real.rpow_pos_of_pos hQ _) (largePairB_pos hp0 hQ hQ1))).2
  exact mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hr _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def productLog (p x : ℝ) : ℝ :=
  Real.log x + (p - 1) * Real.log (1 - x)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem productLog_concave {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (productLog p) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn
  have h1 := hl.2 hx.1 hy.1 ha hb hab
  have h2 := hl.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
  dsimp only [productLog]
  simp only [smul_eq_mul] at h1 h2 ⊢
  have he : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    nlinarith only [hab]
  rw [he] at h2
  have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [hp] : 0 ≤ p - 1)
  nlinarith only [h1, hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem productLog_value {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    productLog p (T ^ p) = p * Real.log (T * largePairB p T ^ (p - 1)) := by
  have hb := largePairB_pos hp hT hT1
  have he : Real.log (1 - T ^ p) = p * Real.log (largePairB p T) := by
    rw [← largePairB_rpow hp hT hT1, Real.log_rpow hb]
  dsimp only [productLog]
  rw [he, Real.log_rpow hT, Real.log_mul hT.ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow hb]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem product_above_left {p Q V T : ℝ} (hp : 1 ≤ p)
    (hQ : 0 < Q) (hV1 : V < 1) (hQT : Q ≤ T) (hTV : T ≤ V)
    (hends : Q * largePairB p Q ^ (p - 1) ≤ V * largePairB p V ^ (p - 1)) :
    Q * largePairB p Q ^ (p - 1) ≤ T * largePairB p T ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT : 0 < T := lt_of_lt_of_le hQ hQT
  have hV : 0 < V := lt_of_lt_of_le hT hTV
  have hT1 : T < 1 := lt_of_le_of_lt hTV hV1
  have hQ1 : Q < 1 := lt_of_le_of_lt hQT hT1
  have hPQ : 0 < Q * largePairB p Q ^ (p - 1) :=
    mul_pos hQ (Real.rpow_pos_of_pos (largePairB_pos hp0 hQ hQ1) _)
  have hPT : 0 < T * largePairB p T ^ (p - 1) :=
    mul_pos hT (Real.rpow_pos_of_pos (largePairB_pos hp0 hT hT1) _)
  have hPV : 0 < V * largePairB p V ^ (p - 1) :=
    mul_pos hV (Real.rpow_pos_of_pos (largePairB_pos hp0 hV hV1) _)
  have hQp : Q ^ p ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hQ _, Real.rpow_lt_one hQ.le hQ1 hp0⟩
  have hVp : V ^ p ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hV _, Real.rpow_lt_one hV.le hV1 hp0⟩
  have hm := (productLog_concave hp).min_le_of_mem_Icc hQp hVp
    ⟨Real.rpow_le_rpow hQ.le hQT hp0.le, Real.rpow_le_rpow hT.le hTV hp0.le⟩
  have hleft : productLog p (Q ^ p) ≤ productLog p (V ^ p) := by
    rw [productLog_value hp0 hQ hQ1, productLog_value hp0 hV hV1]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hPQ hends) hp0.le
  rw [min_eq_left hleft, productLog_value hp0 hQ hQ1, productLog_value hp0 hT hT1] at hm
  have hh := (mul_le_mul_iff_right₀ hp0).mp (by simpa only [mul_comm p] using hm)
  exact (Real.log_le_log_iff hPQ hPT).mp hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem B_le_one {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ≤ 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  exact (largePairB_tangent hp hT hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT.le _) hp0.le))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- On the original complete endpoint interval, T b(T)^(p-1) is bounded below by its Q value. -/
private theorem largePair_base_product_lower {p V T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) ≤ T * largePairB p T ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 ≤ p := by linarith only [hp]
  have hs : 0 ≤ p - 1 := by linarith only [hp]
  have hV0 : 0 < V := by linarith only [hV]
  have hV1 : V < 1 := by linarith only [hVU]
  have hQ0 : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hbQ := largePairB_pos hp0 hQ0 hQ1
  have hbV := largePairB_pos hp0 hV0 hV1
  have hSQ : (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) ≤ 3 / 10 := by
    have hh := Real.rpow_le_rpow hbQ.le (B_le_one hp1 hQ0 hQ1) hs
    rw [Real.one_rpow] at hh
    simpa using mul_le_mul_of_nonneg_left hh hQ0.le
  have hVpow : V ^ p < (2 / 5 : ℝ) :=
    (Real.rpow_le_rpow hV0.le hVU hp0.le).trans_lt
      ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) ≤ 1) hp).trans_lt largePair_fixed_power_bounds.1)
  have hbprod : largePairB p V ^ (p - 1) * largePairB p V = 1 - V ^ p := by
    rw [← Real.rpow_add_one hbV.ne', show p - 1 + 1 = p by ring]
    exact largePairB_rpow hp0 hV0 hV1
  have hbge : 1 - V ^ p ≤ largePairB p V ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left (B_le_one hp1 hV0 hV1) (Real.rpow_nonneg hbV.le (p - 1))
    simpa only [hbprod, mul_one] using hh
  have hSV : (3 / 10 : ℝ) < V * largePairB p V ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left hbge hV0.le
    have hm := mul_nonneg (sub_nonneg.mpr hV) (by linarith only [hVpow] : 0 ≤ 1 - V ^ p)
    nlinarith only [hh, hm, hVpow]
  exact product_above_left hp1 hQ0 hV1 hT hTV (hSQ.trans hSV.le)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual denominator is nondecreasing on the positive-base chart. -/
private theorem largePairD_mono {p r κ x y : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hx : 0 < x) (hy1 : y < 1) (hxy : x ≤ y) :
    largePairD p r κ x ≤ largePairD p r κ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
  have hbX := largePairB_pos hp hx hx1
  have hbY := largePairB_pos hp hy hy1
  have hb : largePairB p y ≤ largePairB p x := by
    apply Real.rpow_le_rpow
      (sub_nonneg.mpr (Real.rpow_lt_one hy.le hy1 hp).le)
    · exact sub_le_sub_left (Real.rpow_le_rpow hx.le hxy hp.le) 1
    · exact one_div_nonneg.mpr hp.le
  have hv : largePairV p r y ≤ largePairV p r x := by
    dsimp only [largePairV]
    apply (div_le_div_iff₀ hy hx).2
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hr) hx.le
    have h2 := mul_le_mul_of_nonneg_left hxy (mul_nonneg hbX.le hr)
    exact h1.trans h2
  have hh := mul_le_mul_of_nonneg_left hv hκ
  dsimp only [largePairD]
  linarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original Q guard supplies positivity and the uniform actual L(T)<=L(Q) bound. -/
private theorem largePairL_uniform {p r κ V T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V)
    (hdQ : 0 < largePairD p r κ (3 / 10)) :
    0 < largePairD p r κ T ∧
      0 ≤ largePairL p r κ T ∧ largePairL p r κ T ≤ largePairL p r κ (3 / 10) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTV, hVU]
  have hQ0 : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hd := largePairD_mono hp0 hr hκ hQ0 hT1 hT
  have hdT : 0 < largePairD p r κ T := lt_of_lt_of_le hdQ hd
  have hSQ : 0 < (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) :=
    mul_pos hQ0 (Real.rpow_pos_of_pos (largePairB_pos hp0 hQ0 hQ1) _)
  have hST : 0 < T * largePairB p T ^ (p - 1) :=
    mul_pos hT0 (Real.rpow_pos_of_pos (largePairB_pos hp0 hT0 hT1) _)
  have hbase := largePair_base_product_lower hp hV hVU hT hTV
  have hden : (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) *
      largePairD p r κ (3 / 10) ≤
      T * largePairB p T ^ (p - 1) * largePairD p r κ T :=
    (mul_le_mul_of_nonneg_right hbase hdQ.le).trans
      (mul_le_mul_of_nonneg_left hd hST.le)
  have hn : 0 ≤ κ * r := mul_nonneg hκ hr
  refine ⟨hdT, div_nonneg hn (mul_nonneg hST.le hdT.le), ?_⟩
  dsimp only [largePairL]
  apply (div_le_div_iff₀ (mul_pos hST hdT) (mul_pos hSQ hdQ)).2
  exact mul_le_mul_of_nonneg_left hden hn
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem inverse_tangent {b s : ℝ} (hb : 0 < b) (hs : 1 ≤ s) :
    1 + s * (1 - b) ≤ b ^ (-s) := by
  have hi : 0 < b⁻¹ := inv_pos.mpr hb
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1 : ℝ) ≤ b⁻¹ - 1 by linarith) hs
  rw [show 1 + (b⁻¹ - 1) = b⁻¹ by ring, ← Real.rpow_neg_eq_inv_rpow] at hh
  have hrec : 1 - b ≤ b⁻¹ - 1 := by
    have he : 2 - b ≤ b⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hb).2
      nlinarith only [sq_nonneg (b - 1)]
    linarith only [he]
  have hm := mul_le_mul_of_nonneg_left hrec (by linarith only [hs] : 0 ≤ s)
  linarith only [hm, hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem ratio_le {b s L : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : 1 ≤ s) (hL : 0 ≤ L) (hLs : L ≤ s) :
    L * b ^ s / (1 + L * b ^ (s + 1)) ≤ L / (1 + L) := by
  have hmul := mul_le_mul_of_nonneg_right hLs (sub_nonneg.mpr hb1)
  have hh : 1 + L * (1 - b) ≤ b ^ (-s) := by
    linarith only [hmul, inverse_tangent hb hs]
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hb.le s)
  have hpow : b ^ s * b ^ (-s) = 1 := by
    rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
  have hprev : b ^ (s + 1) = b ^ s * b := Real.rpow_add_one hb.ne' s
  rw [hpow] at hm
  have h1 : 0 < 1 + L := by linarith only [hL]
  have h2 : 0 < 1 + L * b ^ (s + 1) := by positivity
  apply (div_le_div_iff₀ h2 h1).2
  rw [hprev]
  have hx : b ^ s * (1 + L) ≤ 1 + L * (b ^ s * b) := by nlinarith only [hm]
  nlinarith only [mul_le_mul_of_nonneg_left hx hL]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original upper bound on L(Q) gives the reference ratio used by the angular estimate. -/
private theorem largePair_reference_ratio_bound {p r κ : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20) :
    κ * r / (3 / 10 : ℝ) ≤ (p - 2) / (p - 2 + 20 / 11) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  let b := largePairB p (3 / 10)
  let L := largePairL p r κ (3 / 10)
  let z := κ * r / (3 / 10 : ℝ)
  have hb : 0 < b := largePairB_pos hp0 hQ hQ1
  have hb1 : b ≤ 1 := (largePairB_tangent (by linarith only [hp]) hQ hQ1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hQ.le p) hp0.le))
  have hL : 0 ≤ L := by
    dsimp only [L, largePairL]
    exact div_nonneg (mul_nonneg hκ hr)
      (mul_pos (mul_pos hQ (Real.rpow_pos_of_pos hb _)) hd).le
  have hLs : L ≤ p - 1 := by dsimp only [L]; linarith only [hLU, hp]
  have hbprod : b ^ (p - 1) * b = b ^ p := by
    rw [← Real.rpow_add_one hb.ne', show p - 1 + 1 = p by ring]
  have hrel : L * b ^ (p - 1) * (1 - b * z) = z := by
    have hden : (3 / 10 : ℝ) * b ^ (p - 1) * largePairD p r κ (3 / 10) ≠ 0 :=
      (mul_pos (mul_pos hQ (Real.rpow_pos_of_pos hb _)) hd).ne'
    have he := (div_eq_iff hden).1
      (rfl : L = κ * r / ((3 / 10 : ℝ) * b ^ (p - 1) * largePairD p r κ (3 / 10)))
    have hdEq : largePairD p r κ (3 / 10) = 1 - b * z := by
      dsimp only [largePairD, largePairV, b, z]
      ring
    have hz : (3 / 10 : ℝ) * z = κ * r := by dsimp only [z]; ring
    rw [hdEq] at he
    nlinarith only [he, hz]
  have he : z = L * b ^ (p - 1) / (1 + L * b ^ p) := by
    apply (eq_div_iff (show 1 + L * b ^ p ≠ 0 by positivity)).2
    rw [← hbprod]
    nlinarith only [hrel]
  have hh := ratio_le hb hb1 (by linarith only [hp] : 1 ≤ p - 1) hL hLs
  rw [show p - 1 + 1 = p by ring] at hh
  rw [← he] at hh
  refine hh.trans ?_
  have hden : 0 < p - 2 + (20 / 11 : ℝ) := by linarith only [hp]
  apply (div_le_div_iff₀ (by linarith only [hL] : 0 < 1 + L) hden).2
  dsimp only [L]
  nlinarith only [hLU]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def angularScalarLog (x : ℝ) : ℝ :=
  Real.log (x + 2) + x * (Real.log x - Real.log (x + 20 / 11)) -
    x / (x + 2) * Real.log 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem exp_angularScalarLog {x : ℝ} (hx : 0 < x) :
    Real.exp (angularScalarLog x) =
      (x + 2) * ((x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2))) ^ x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have hr : 0 < (x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2)) :=
    div_pos (div_pos hx hc) (Real.rpow_pos_of_pos (by norm_num) _)
  have he : angularScalarLog x = Real.log (x + 2) +
      Real.log ((x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2))) * x := by
    rw [Real.log_div (div_pos hx hc).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_div hx.ne' hc.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    dsimp only [angularScalarLog]
    field_simp [ha.ne']
    <;> ring
  rw [he, Real.exp_add, Real.exp_log ha, Real.rpow_def_of_pos hr]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem quotient_le_of_bounds {a b A B : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hA : 0 ≤ A) (ha : a ≤ A) (hBb : B ≤ b) :
    a / b ≤ A / B := by
  apply (div_le_div_iff₀ hb hB).2
  exact (mul_le_mul_of_nonneg_right ha hB.le).trans
    (mul_le_mul_of_nonneg_left hBb hA)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem angularScalarLog_endpoints :
    Real.exp (angularScalarLog (7 / 10)) < (19 / 20 : ℝ) ∧
      Real.exp (angularScalarLog (9 / 4)) < (19 / 20 : ℝ) := by
  constructor
  · rw [exp_angularScalarLog (by norm_num : (0 : ℝ) < 7 / 10)]
    have hk := largePair_angular_endpoint_parameters.1.le
    have hr := largePair_angular_endpoint_parameters.2.2.1.le
    have hdiv : ((7 / 10 : ℝ) / (7 / 10 + 20 / 11)) /
        (2 : ℝ) ^ ((1 : ℝ) / ((7 / 10 : ℝ) + 2)) ≤ (279 / 1000 : ℝ) / (129 / 100) := by
      apply quotient_le_of_bounds
        (b := (2 : ℝ) ^ (1 / ((7 / 10 : ℝ) + 2)))
        (A := (279 / 1000 : ℝ)) (B := (129 / 100 : ℝ))
        (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num) (by norm_num) hr
      convert! hk using 1 <;> norm_num
    have hp := Real.rpow_le_rpow
      (div_nonneg (by norm_num : (0 : ℝ) ≤ (7 / 10 : ℝ) / (7 / 10 + 20 / 11))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / ((7 / 10 : ℝ) + 2))))
      hdiv (by norm_num : (0 : ℝ) ≤ 7 / 10)
    have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 7 / 10 + 2)
    apply hm.trans_lt
    convert! largePair_angular_fixed_endpoint_bounds.1 using 1 <;> norm_num
  · rw [exp_angularScalarLog (by norm_num : (0 : ℝ) < 9 / 4)]
    have hk := largePair_angular_endpoint_parameters.2.1.le
    have hr := largePair_angular_endpoint_parameters.2.2.2.le
    have hdiv : ((9 / 4 : ℝ) / (9 / 4 + 20 / 11)) /
        (2 : ℝ) ^ ((1 : ℝ) / ((9 / 4 : ℝ) + 2)) ≤ (554 / 1000 : ℝ) / (117 / 100) := by
      apply quotient_le_of_bounds
        (b := (2 : ℝ) ^ (1 / ((9 / 4 : ℝ) + 2)))
        (A := (554 / 1000 : ℝ)) (B := (117 / 100 : ℝ))
        (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num) (by norm_num) hr
      convert! hk using 1 <;> norm_num
    have hp := Real.rpow_le_rpow
      (div_nonneg (by norm_num : (0 : ℝ) ≤ (9 / 4 : ℝ) / (9 / 4 + 20 / 11))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / ((9 / 4 : ℝ) + 2))))
      hdiv (by norm_num : (0 : ℝ) ≤ 9 / 4)
    have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 9 / 4 + 2)
    apply hm.trans_lt
    convert! largePair_angular_fixed_endpoint_bounds.2 using 1 <;> norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original angular scalar expression is below .95 for every beta in the closed range. -/
private theorem largePair_angular_scalar {β : ℝ} (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) :
    (β + 2) * ((β / (β + 20 / 11)) / (2 : ℝ) ^ (1 / (β + 2))) ^ β < (19 / 20 : ℝ) := by
  have hc : ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) angularScalarLog :=
    largePair_angular_log_convex
  have hm := hc.le_max_of_mem_Icc (by norm_num : (7 / 10 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4))
    (by norm_num : (9 / 4 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4)) ⟨hβ, hβU⟩
  have he := Real.exp_le_exp.mpr hm
  have hmax : Real.exp (max (angularScalarLog (7 / 10)) (angularScalarLog (9 / 4))) <
      (19 / 20 : ℝ) := by
    rcases le_total (angularScalarLog (7 / 10)) (angularScalarLog (9 / 4)) with h | h
    · rw [max_eq_right h]
      exact angularScalarLog_endpoints.2
    · rw [max_eq_left h]
      exact angularScalarLog_endpoints.1
  rw [← exp_angularScalarLog (by linarith only [hβ] : 0 < β)]
  exact he.trans_lt hmax
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The scalar reserve and actual ratio transport pay the strict angular smallness bound. -/
private theorem largePair_angular_small_ratio {p r κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r)
    (hκeq : κ = (2 : ℝ) ^ (1 / p)) (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    p * (r / T) ^ (p - 2) < largePairB p T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hbound := largePair_reference_ratio_bound hp hr hκ.le hd hLU
  have hz : r / (3 / 10 : ℝ) ≤ ((p - 2) / (p - 2 + 20 / 11)) / κ := by
    apply (le_div_iff₀ hκ).2
    convert! hbound using 1 <;> ring
  have hpow := Real.rpow_le_rpow (div_nonneg hr hQ.le) hz
    (by linarith only [hp] : 0 ≤ p - 2)
  have hscalar := largePair_angular_scalar
    (by linarith only [hp] : (7 / 10 : ℝ) ≤ p - 2)
    (by linarith only [hpU] : p - 2 ≤ 9 / 4)
  have hscalar' : p * (((p - 2) / (p - 2 + 20 / 11)) / κ) ^ (p - 2) < (19 / 20 : ℝ) := by
    rw [hκeq]
    convert! hscalar using 1 <;> congr 1 <;> ring
  have hQnum : p * (r / (3 / 10 : ℝ)) ^ (p - 2) < largePairB p (3 / 10) := by
    have hm := mul_le_mul_of_nonneg_left hpow hp0.le
    have hb := largePairB_at_three_tenths hp
    linarith only [hm, hscalar', hb]
  have hratio := largePair_angular_ratio_uniform hp hr hT hTU
  have hm := mul_le_mul_of_nonneg_left hratio hp0.le
  have hQratio : p * ((r / (3 / 10 : ℝ)) ^ (p - 2) / largePairB p (3 / 10)) < 1 := by
    rw [← mul_div_assoc]
    exact (div_lt_one (largePairB_pos hp0 hQ hQ1)).2 hQnum
  have hTratio : p * (r / T) ^ (p - 2) / largePairB p T < 1 := by
    rw [mul_div_assoc]
    exact hm.trans_lt hQratio
  exact (div_lt_one (largePairB_pos hp0 hT0 hT1)).1 hTratio
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original reference normalization and Q guard pay H>0 and angular domination. -/
private theorem largePair_angular_forward {p r C κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    0 < largePairH p r C T ∧
      (C * (r / T)) ^ (p - 1) ≤
        largePairV p r T * ((1 - C ^ (p - 1) * largePairB p T) / T ^ p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 < p - 1 := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hC : 0 < C := by
    rw [hCeq]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hC1 : C ≤ 1 := by
    rw [hCeq]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by have := Real.rpow_nonneg hr p; linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le)
  have hc : 0 < C ^ (p - 1) := Real.rpow_pos_of_pos hC _
  have hc1 : C ^ (p - 1) ≤ 1 := Real.rpow_le_one hC.le hC1 hs.le
  have hz : 0 ≤ r / T := div_nonneg hr hT0.le
  have hzU : r / T < (1 / 2 : ℝ) := (div_lt_iff₀ hT0).2 (by linarith only [hrU, hT])
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ largePairV p r T := by
    dsimp only [largePairV]
    exact div_nonneg (mul_nonneg hb.le hr) hT0.le
  have hvU : largePairV p r T < (1 / 2 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hb1 hz
    dsimp only [largePairV]
    rw [mul_div_assoc]
    simp only [one_mul] at hh
    exact hh.trans_lt hzU
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  have hL0 := largePairL0_lower (c := C ^ (p - 1)) (by linarith only [hp]) hT0 hT1 hc.le hc1
  have hL0pos : 0 < L0 := lt_of_lt_of_le (div_pos hc hp0) hL0
  have hpred : (r / T) ^ (p - 1) = (r / T) ^ (p - 2) * (r / T) := by
    rw [← Real.rpow_add_one' hz (show p - 2 + 1 ≠ 0 by linarith only [hp])]
    congr 1
    ring
  have hsmall := largePair_angular_small_ratio hp hpU hr hκeq hd hLU hT hTU
  have hUlower : (C * (r / T)) ^ (p - 1) ≤ largePairV p r T * (C ^ (p - 1) / p) := by
    rw [Real.mul_rpow hC.le hz, hpred]
    dsimp only [largePairV]
    rw [show largePairB p T * r / T * (C ^ (p - 1) / p) =
      (largePairB p T * (r / T) * C ^ (p - 1)) / p by ring]
    apply (le_div_iff₀ hp0).2
    have hh := mul_le_mul_of_nonneg_left hsmall.le (mul_nonneg hc.le hz)
    nlinarith only [hh]
  have hUv : (C * (r / T)) ^ (p - 1) ≤ largePairV p r T * L0 :=
    hUlower.trans (mul_le_mul_of_nonneg_left hL0 hv)
  have hH : largePairH p r C T = L0 - (C * (r / T)) ^ (p - 1) := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0]
    rw [Real.mul_rpow hC.le hz, Real.div_rpow hr hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  refine ⟨?_, hUv⟩
  rw [hH]
  have hh := mul_lt_mul_of_pos_right hvU hL0pos
  linarith only [hUv, hh, hL0pos]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The actual unseparated endpoint function is bounded by its two endpoint values. -/
private theorem largePairK1_le_max_endpoints {p r C κ V T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    largePairK1 p r C κ T ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have hκ : 0 ≤ κ := by
    rw [hκeq]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hV1 : V < 1 := by linarith only [hVU]
  have hchart {x : ℝ} (hx : x ∈ Icc (3 / 10 : ℝ) V) :
      0 < largePairH p r C x ∧ 0 < largePairR p r C κ x ∧
        0 < largePairD p r κ x ∧ largePairL p r κ x ≤ 11 * (p - 2) / 20 := by
    have hdx := largePairL_uniform hp hr.le hκ hV hVU hx.1 hx.2 hdQ
    have hrx := largePairR_uniform (V := V) (T := x) (by linarith only [hp]) hr.le hC hκ hCeq
      hQ hV1 hx.1 hx.2 hguard hRQ
    have hhx := largePair_angular_forward hp hpU hr.le hrU hCeq hκeq hdQ hLU hx.1 (hx.2.trans hVU)
    exact ⟨hhx.1, hrx.2, hdx.1, hdx.2.2.trans hLU⟩
  apply Calculus.le_max_endpoints_of_critical_second_positive
    (f := largePairK1 p r C κ) (a := 3 / 10) (b := V) ?_ ?_ ⟨hT, hTV⟩
  · intro x hx
    have hh := hchart hx
    exact (contDiffAt_largePairK1 1 (r := r) (C := C) (κ := κ) hp0
      (lt_of_lt_of_le hQ hx.1) (lt_of_le_of_lt hx.2 hV1)
      hh.2.1.ne' hh.2.2.1.ne').continuousAt.continuousWithinAt
  · intro x hx hz
    have hh := hchart ⟨hx.1.le, hx.2.le⟩
    exact largePairK1_second_pos_at_critical hp hpU hr hCeq hκeq hQ.le
      (lt_trans hQ hx.1) (lt_trans hx.2 hV1) hx.1.le hguard
      hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hz
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The negative angular endpoint never exceeds the positive endpoint under the original bounds. -/
private theorem largePair_angular_endpoint_sq {L0 U v κ η : ℝ}
    (hL0 : 0 < L0) (hU : 0 ≤ U) (hv : 0 ≤ v) (hvU : v ≤ 1 / 2)
    (hκ : (7 / 6 : ℝ) ≤ κ) (hη : 0 ≤ η) (hηU : η ≤ 17 / 10)
    (hprod : κ * η = 2) (hd : 0 < 1 - κ * v) (hUv : U ≤ v * L0) :
    (L0 + η * U) ^ 2 * (1 - κ * v) ^ 2 ≤
      (L0 - U) ^ 2 * (1 + 2 * η * v + 2 * v ^ 2) := by
  let A := η - 1 / 6
  have hv1 : 0 < 1 - v := by linarith
  have hgap : 0 ≤ L0 - U := by nlinarith only [hUv, hL0, hvU]
  have hAlo : -(1 / 6 : ℝ) ≤ A := by dsimp [A]; linarith
  have hAhi : A ≤ 23 / 15 := by dsimp [A]; linarith
  have hAabs : |A| ≤ 23 / 15 := abs_le.mpr ⟨by linarith, hAhi⟩
  have hAsq : A ^ 2 ≤ 8 / 3 := by
    have hh := (sq_le_sq₀ (abs_nonneg A) (by norm_num : (0 : ℝ) ≤ 23 / 15)).2 hAabs
    rw [sq_abs] at hh
    norm_num at hh
    linarith
  have h1A : 0 ≤ 1 + A * v := by
    have hh := mul_nonneg hv (sub_nonneg.mpr hAlo)
    nlinarith only [hh, hvU]
  have hshape : (1 + A * v) ^ 2 ≤ 1 + 2 * η * v + 2 * v ^ 2 := by
    have h0 := mul_nonneg (sub_nonneg.mpr hAsq) (sq_nonneg v)
    have h1 := mul_nonneg hv (sub_nonneg.mpr hvU)
    dsimp [A] at h0 h1 ⊢
    nlinarith only [h0, h1]
  have hlin : (1 - κ * v) * (1 + η * v) ≤ (1 - v) * (1 + A * v) := by
    have h0 := mul_nonneg (sub_nonneg.mpr hκ) hv
    have h1 := mul_nonneg (by dsimp [A]; linarith : 0 ≤ 2 - A) (sq_nonneg v)
    have he : (1 - v) * (1 + A * v) - (1 - κ * v) * (1 + η * v) =
        (κ - 7 / 6) * v + (2 - A) * v ^ 2 := by
      dsimp [A]
      nlinarith only [congrArg (fun z : ℝ => z * v ^ 2) hprod]
    linarith only [he, h0, h1]
  have hfrac : (L0 + η * U) * (1 - v) ≤ (L0 - U) * (1 + η * v) := by
    have hh := mul_nonneg (by linarith : 0 ≤ 1 + η) (sub_nonneg.mpr hUv)
    nlinarith only [hh]
  have hpaid : (1 - κ * v) * (L0 + η * U) ≤ (L0 - U) * (1 + A * v) := by
    have h0 := mul_le_mul_of_nonneg_left hfrac hd.le
    have h1 := mul_le_mul_of_nonneg_left hlin hgap
    apply (mul_le_mul_iff_left₀ hv1).mp
    nlinarith only [h0, h1]
  have hnonneg : 0 ≤ (1 - κ * v) * (L0 + η * U) := by positivity
  have hsq := pow_le_pow_left₀ hnonneg hpaid 2
  have hsecond := mul_le_mul_of_nonneg_left hshape (sq_nonneg (L0 - U))
  calc
    _ = ((1 - κ * v) * (L0 + η * U)) ^ 2 := by ring
    _ ≤ ((L0 - U) * (1 + A * v)) ^ 2 := hsq
    _ ≤ _ := by nlinarith only [hsecond]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private noncomputable def largePairK2 (p r C κ T : ℝ) : ℝ :=
  T ^ (p - 2) *
    (((1 - C ^ (p - 1) * largePairB p T) / T ^ p) +
      (2 / κ) * (C * (r / T)) ^ (p - 1)) ^ 2 /
    (largePairR p r C κ T *
      (1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The negative actual angular endpoint is dominated on the full original closed chart. -/
private theorem largePairK2_le_K1 {p r C κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    largePairK2 p r C κ T ≤ largePairK1 p r C κ T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hη : 0 ≤ 2 / κ := div_nonneg (by norm_num) hκ.le
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hdx := largePairL_uniform (V := 7 / 10) hp hr hκ.le (by norm_num) le_rfl hT hTU hdQ
  have hrx := largePairR_uniform (V := 7 / 10) (T := T) (by linarith only [hp]) hr hC.le hκ.le hCeq
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num) hT hTU hguard hRQ
  have hforward := largePair_angular_forward hp hpU hr hrU hCeq hκeq hdQ hLU hT hTU
  let U := (C * (r / T)) ^ (p - 1)
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  have hU : 0 ≤ U := Real.rpow_nonneg (mul_nonneg hC.le (div_nonneg hr hT0.le)) _
  have hsplit : largePairH p r C T = L0 - U := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0, U]
    rw [Real.mul_rpow hC.le (div_nonneg hr hT0.le), Real.div_rpow hr hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hL0 : 0 < L0 := by rw [hsplit] at hforward; linarith only [hforward.1, hU]
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ largePairV p r T := div_nonneg (mul_nonneg hb.le hr) hT0.le
  have hvU : largePairV p r T ≤ (1 / 2 : ℝ) := by
    have hz : r / T ≤ (1 / 2 : ℝ) := (div_le_iff₀ hT0).2 (by linarith only [hrU, hT])
    have hh := mul_le_mul_of_nonneg_right hb1 (div_nonneg hr hT0.le)
    simp only [one_mul] at hh
    change largePairB p T * r / T ≤ (1 / 2 : ℝ)
    rw [mul_div_assoc]
    exact hh.trans hz
  have hprod : κ * (2 / κ) = 2 := mul_div_cancel₀ _ hκ.ne'
  have hsquare := largePair_angular_endpoint_sq hL0 hU hv hvU hbounds.1 hη hbounds.2
    hprod hdx.1 hforward.2
  rw [← hsplit] at hsquare
  have hang : 0 < 1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2 := by
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη) hv
    nlinarith only [hh, sq_nonneg (largePairV p r T)]
  unfold largePairK2 largePairK1
  change T ^ (p - 2) * (L0 + (2 / κ) * U) ^ 2 /
      (largePairR p r C κ T * (1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2)) ≤ _
  apply (div_le_div_iff₀ (mul_pos hrx.2 hang) (mul_pos hrx.2 (sq_pos_of_pos hdx.1))).2
  have hh := mul_le_mul_of_nonneg_left hsquare
    (mul_nonneg (Real.rpow_nonneg hT0.le (p - 2)) hrx.2.le)
  simpa only [largePairD, mul_assoc, mul_left_comm, mul_comm] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both angular endpoint functions on the whole interval need only the two original T endpoints. -/
private theorem largePair_two_endpoint_bound {p r C κ V T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    max (largePairK1 p r C κ T) (largePairK2 p r C κ T) ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) := by
  rw [max_eq_left (largePairK2_le_K1 hp hpU hr.le hrU hCeq hκeq hRQ hdQ hguard hLU hT (hTV.trans hVU))]
  exact largePairK1_le_max_endpoints hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- All real angular parameters are controlled by the two original angular endpoint quotients. -/
private theorem largePair_angular_envelope {L0 U v κ η j Z : ℝ}
    (hU : 0 ≤ U) (hv : 0 ≤ v) (hκ : 1 ≤ κ) (hκsq : κ ^ 2 ≤ 2)
    (hη : 0 ≤ η) (hd : 0 < 1 - κ * v)
    (hj : -η ≤ j) (hf : 0 ≤ L0 - U * j)
    (hZlin : 1 - 2 * v * j + 2 * v ^ 2 ≤ Z) (hZd : (1 - κ * v) ^ 2 ≤ Z) :
    (L0 - U * j) ^ 2 ≤
      max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
        ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) * Z := by
  let K := max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
    ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2))
  have hd2 : 0 < (1 - κ * v) ^ 2 := sq_pos_of_pos hd
  have hga : 0 < 1 + 2 * η * v + 2 * v ^ 2 := by positivity
  have hK : 0 ≤ K := (div_nonneg (sq_nonneg _) hd2.le).trans (le_max_left _ _)
  have hleft : (L0 - U) ^ 2 ≤ K * (1 - κ * v) ^ 2 :=
    (div_le_iff₀ hd2).1 (le_max_left _ _)
  have hright : (L0 + η * U) ^ 2 ≤ K * (1 + 2 * η * v + 2 * v ^ 2) :=
    (div_le_iff₀ hga).1 (le_max_right _ _)
  by_cases hj1 : 1 ≤ j
  · have hfu : L0 - U * j ≤ L0 - U := by
      nlinarith only [mul_nonneg hU (sub_nonneg.mpr hj1)]
    have hsq := pow_le_pow_left₀ hf hfu 2
    exact (hsq.trans hleft).trans (mul_le_mul_of_nonneg_left hZd hK)
  · have hj1' : j ≤ 1 := (lt_of_not_ge hj1).le
    have hgb : (1 - κ * v) ^ 2 ≤ 1 - 2 * v + 2 * v ^ 2 := by
      have h1 := mul_nonneg (sub_nonneg.mpr hκ) hv
      have h2 := mul_nonneg (sub_nonneg.mpr hκsq) (sq_nonneg v)
      nlinarith only [h1, h2]
    have hleft' : (L0 - U) ^ 2 ≤ K * (1 - 2 * v + 2 * v ^ 2) :=
      hleft.trans (mul_le_mul_of_nonneg_left hgb hK)
    have h1 := mul_nonneg (sub_nonneg.mpr hj1') (sub_nonneg.mpr hright)
    have h2 := mul_nonneg (by linarith only [hj] : 0 ≤ j + η) (sub_nonneg.mpr hleft')
    have h3 := mul_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hj1') (by linarith only [hj] : 0 ≤ j + η))
      (by linarith only [hη] : 0 ≤ 1 + η)) (sq_nonneg U)
    have he : (1 + η) * (K * (1 - 2 * v * j + 2 * v ^ 2) - (L0 - U * j) ^ 2) =
        (1 - j) * (K * (1 + 2 * η * v + 2 * v ^ 2) - (L0 + η * U) ^ 2) +
        (j + η) * (K * (1 - 2 * v + 2 * v ^ 2) - (L0 - U) ^ 2) +
        (1 - j) * (j + η) * (1 + η) * U ^ 2 := by ring
    have hpaid : (L0 - U * j) ^ 2 ≤ K * (1 - 2 * v * j + 2 * v ^ 2) := by
      have hh : 0 ≤ (1 + η) * (K * (1 - 2 * v * j + 2 * v ^ 2) - (L0 - U * j) ^ 2) := by
        rw [he]
        exact add_nonneg (add_nonneg h1 h2) h3
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith only [hη] : 0 < 1 + η))
    exact hpaid.trans (mul_le_mul_of_nonneg_left hZlin hK)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
private theorem two_sum_le {t a b : ℝ} (ht : 1 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a ^ t + b ^ t = 1) : a + b ≤ (2 : ℝ) ^ (1 - 1 / t) := by
  have hconj : t.HolderConjugate (t / (t - 1)) := .conjExponent ht
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![a,b] : Fin 2 → ℝ)
    (![1,1] : Fin 2 → ℝ) hconj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, abs_one,
    Real.one_rpow, mul_one, hunit, one_mul] at hh
  have hexp : 1 / (t / (t - 1)) = 1 - 1 / t := by
    field_simp [show t ≠ 0 by linarith only [ht], show t - 1 ≠ 0 by linarith only [ht]]
    <;> ring
  rw [hexp] at hh
  convert! hh using 1 <;> norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
private theorem abs_gradient {p x : ℝ} (hp : 1 < p) : |_root_.HlawkaSchatten.powerGradient p x| = |x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_add_one' (abs_nonneg x) (show p - 2 + 1 ≠ 0 by linarith only [hp])]
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
private theorem scalar_unit_powers {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ p ≤ a ^ (2 : ℕ) ∧ a ^ (2 * (p - 1)) ≤ a ^ p := by
  by_cases ha0 : a = 0
  · subst a
    rw [Real.zero_rpow (show p ≠ 0 by linarith only [hp]), zero_pow (by decide),
      Real.zero_rpow (show 2 * (p - 1) ≠ 0 by linarith only [hp])]
    exact ⟨le_rfl, le_rfl⟩
  · have haP : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    constructor
    · convert! Real.rpow_le_rpow_of_exponent_ge haP ha1 hp using 1 <;> norm_num
    · exact Real.rpow_le_rpow_of_exponent_ge haP ha1 (by linarith only [hp])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
/-- All signed off-axis unit rows satisfy the two Holder bounds and both Euclidean comparisons. -/
private theorem largePair_unit_offaxis {p x y : ℝ} (hp : 2 ≤ p)
    (hunit : |x| ^ p + |y| ^ p = 1) :
    |x + y| ≤ 2 / (2 : ℝ) ^ (1 / p) ∧
      _root_.HlawkaSchatten.powerGradient p x + _root_.HlawkaSchatten.powerGradient p y ≤ (2 : ℝ) ^ (1 / p) ∧
      1 ≤ x ^ 2 + y ^ 2 ∧ (_root_.HlawkaSchatten.powerGradient p x) ^ 2 + (_root_.HlawkaSchatten.powerGradient p y) ^ 2 ≤ 1 := by
  have hp1 : 1 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 < p - 1 := by linarith only [hp]
  have hx1 : |x| ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg x) zero_le_one hp0).1
    rw [Real.one_rpow]
    linarith only [hunit, Real.rpow_nonneg (abs_nonneg y) p]
  have hy1 : |y| ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg y) zero_le_one hp0).1
    rw [Real.one_rpow]
    linarith only [hunit, Real.rpow_nonneg (abs_nonneg x) p]
  have hsum := two_sum_le hp1 (abs_nonneg x) (abs_nonneg y) hunit
  have heta : (2 : ℝ) ^ (1 - 1 / p) = 2 / (2 : ℝ) ^ (1 / p) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [heta] at hsum
  let q := p / (p - 1)
  have hq : 1 < q := (one_lt_div hs).2 (by linarith)
  have hprod : (p - 1) * q = p := by dsimp only [q]; field_simp [hs.ne']
  have hqunit : (|x| ^ (p - 1)) ^ q + (|y| ^ (p - 1)) ^ q = 1 := by
    rw [← Real.rpow_mul (abs_nonneg x), ← Real.rpow_mul (abs_nonneg y), hprod]
    exact hunit
  have hgsum := two_sum_le hq (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg (abs_nonneg y) _) hqunit
  have hqexp : 1 - 1 / q = 1 / p := by
    dsimp only [q]
    field_simp [hp0.ne', hs.ne']
    <;> ring
  rw [hqexp] at hgsum
  have hgrad : _root_.HlawkaSchatten.powerGradient p x + _root_.HlawkaSchatten.powerGradient p y ≤ (2 : ℝ) ^ (1 / p) := by
    rw [← abs_gradient hp1, ← abs_gradient hp1] at hgsum
    exact (add_le_add (le_abs_self _) (le_abs_self _)).trans hgsum
  have hxp := scalar_unit_powers hp (abs_nonneg x) hx1
  have hyp := scalar_unit_powers hp (abs_nonneg y) hy1
  have hxsq : (_root_.HlawkaSchatten.powerGradient p x) ^ 2 = |x| ^ (2 * (p - 1)) := by
    rw [← sq_abs, abs_gradient hp1, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    ring
  have hysq : (_root_.HlawkaSchatten.powerGradient p y) ^ 2 = |y| ^ (2 * (p - 1)) := by
    rw [← sq_abs, abs_gradient hp1, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
    congr 1
    ring
  refine ⟨(abs_add_le x y).trans hsum, hgrad, ?_, ?_⟩
  · rw [sq_abs] at hxp hyp
    linarith only [hxp.1, hyp.1, hunit]
  · rw [hxsq, hysq]
    linarith only [hxp.2, hyp.2, hunit]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
/-- The original exponent range supplies kappa^2<=2 without a numerical premise. -/
private theorem largePair_kappa_sq_le_two {p : ℝ} (hp : 2 ≤ p) : ((2 : ℝ) ^ (1 / p)) ^ 2 ≤ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hexp : (2 : ℝ) / p ≤ 1 := (div_le_one hp0).2 hp
  calc
    _ = (2 : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := Real.rpow_one _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
/-- Every actual signed unit row satisfies both distance estimates required by the angular envelope. -/
private theorem largePair_unit_distance {p x y v : ℝ} (hp : 2 ≤ p)
    (hunit : |x| ^ p + |y| ^ p = 1) (hv : 0 ≤ v)
    (hd : 0 < 1 - (2 : ℝ) ^ (1 / p) * v) :
    1 - 2 * v * (x + y) + 2 * v ^ 2 ≤ (x - v) ^ 2 + (y - v) ^ 2 ∧
      (1 - (2 : ℝ) ^ (1 / p) * v) ^ 2 ≤ (x - v) ^ 2 + (y - v) ^ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hu := largePair_unit_offaxis hp hunit
  have hxE : _root_.HlawkaSchatten.powerGradient p x * x = |x| ^ p := by
    rw [_root_.HlawkaSchatten.powerGradient_mul_self hp0, _root_.HlawkaSchatten.powerPotential]
    field_simp [hp0.ne']
  have hyE : _root_.HlawkaSchatten.powerGradient p y * y = |y| ^ p := by
    rw [_root_.HlawkaSchatten.powerGradient_mul_self hp0, _root_.HlawkaSchatten.powerPotential]
    field_simp [hp0.ne']
  let J := _root_.HlawkaSchatten.powerGradient p x * (x - v) + _root_.HlawkaSchatten.powerGradient p y * (y - v)
  let Z := (x - v) ^ 2 + (y - v) ^ 2
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ : 1 - (2 : ℝ) ^ (1 / p) * v ≤ J := by
    have hh := mul_le_mul_of_nonneg_left hu.2.1 hv
    dsimp only [J]
    nlinarith only [hh, hxE, hyE, hunit]
  have hcs : J ^ 2 ≤ ((_root_.HlawkaSchatten.powerGradient p x) ^ 2 + (_root_.HlawkaSchatten.powerGradient p y) ^ 2) * Z := by
    dsimp only [J, Z]
    nlinarith only [sq_nonneg (_root_.HlawkaSchatten.powerGradient p x * (y - v) - _root_.HlawkaSchatten.powerGradient p y * (x - v))]
  have hbound : ((_root_.HlawkaSchatten.powerGradient p x) ^ 2 + (_root_.HlawkaSchatten.powerGradient p y) ^ 2) * Z ≤ Z := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2.2.2 hZ
  have hJZ : J ^ 2 ≤ Z := hcs.trans hbound
  refine ⟨?_, ?_⟩
  · nlinarith only [hu.2.2.1]
  · exact (pow_le_pow_left₀ hd.le hJ 2).trans hJZ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
/-- Actual normalized forward response against the actual reverse and squared-distance lower factors. -/
private theorem largePair_unit_response {p r C κ V T x y : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1) :
    let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
    let U := (C * (r / T)) ^ (p - 1)
    T ^ (p - 2) * (L0 - U * (x + y)) ^ 2 ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) * largePairR p r C κ T *
        ((x - largePairV p r T) ^ 2 + (y - largePairV p r T) ^ 2) := by
  dsimp only
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  let U := (C * (r / T)) ^ (p - 1)
  let v := largePairV p r T
  let η := 2 / κ
  let Z := (x - v) ^ 2 + (y - v) ^ 2
  let M := max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
    ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2))
  have hp2 : 2 ≤ p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hTU := hTV.trans hVU
  have hT1 : T < 1 := by linarith only [hTU]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hη : 0 ≤ η := div_nonneg (by norm_num) hκ.le
  have hU : 0 ≤ U := Real.rpow_nonneg (mul_nonneg hC.le (div_nonneg hr.le hT0.le)) _
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hb.le hr.le) hT0.le
  have hvU : v ≤ (1 / 2 : ℝ) := by
    have hz : r / T ≤ (1 / 2 : ℝ) := (div_le_iff₀ hT0).2 (by linarith only [hrU, hT])
    have hh := mul_le_mul_of_nonneg_right hb1 (div_nonneg hr.le hT0.le)
    simp only [one_mul] at hh
    change largePairB p T * r / T ≤ (1 / 2 : ℝ)
    rw [mul_div_assoc]
    exact hh.trans hz
  have hforward := largePair_angular_forward hp hpU hr.le hrU hCeq hκeq hdQ hLU hT hTU
  have hsplit : largePairH p r C T = L0 - U := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0, U]
    rw [Real.mul_rpow hC.le (div_nonneg hr.le hT0.le), Real.div_rpow hr.le hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hL0 : 0 < L0 := by rw [hsplit] at hforward; linarith only [hforward.1, hU]
  have hu := largePair_unit_offaxis hp2 hunit
  rw [← hκeq] at hu
  have hj := abs_le.mp hu.1
  have hηv : η * v < 1 := by
    have hh := mul_le_mul hbounds.2 hvU hv (by norm_num : (0 : ℝ) ≤ 17 / 10)
    linarith only [hh]
  have hf : 0 ≤ L0 - U * (x + y) := by
    have h1 := mul_le_mul_of_nonneg_left hforward.2 hη
    have h2 := mul_lt_mul_of_pos_right hηv hL0
    have h3 := mul_le_mul_of_nonneg_left hj.2 hU
    nlinarith only [h1, h2, h3]
  have hdx := largePairL_uniform hp hr.le hκ.le hV hVU hT hTV hdQ
  have hrx := largePairR_uniform (V := V) (T := T) hp2 hr.le hC.le hκ.le hCeq
    (by norm_num : (0 : ℝ) < 3 / 10) (by linarith only [hVU]) hT hTV hguard hRQ
  have hdist := largePair_unit_distance hp2 hunit hv (by simpa only [hκeq, largePairD, v] using hdx.1)
  rw [← hκeq] at hdist
  have hκsq : κ ^ 2 ≤ 2 := by rw [hκeq]; exact largePair_kappa_sq_le_two hp2
  have henv := largePair_angular_envelope hU hv (by linarith only [hbounds.1]) hκsq hη hdx.1
    hj.1 hf hdist.1 hdist.2
  have hscale1 : (T ^ (p - 2) / largePairR p r C κ T) *
      ((L0 - U) ^ 2 / (1 - κ * v) ^ 2) = largePairK1 p r C κ T := by
    unfold largePairK1
    rw [hsplit]
    dsimp only [largePairD, v]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscale2 : (T ^ (p - 2) / largePairR p r C κ T) *
      ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) = largePairK2 p r C κ T := by
    unfold largePairK2
    dsimp only [L0, U, η, v]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscale : (T ^ (p - 2) / largePairR p r C κ T) * M =
      max (largePairK1 p r C κ T) (largePairK2 p r C κ T) := by
    rw [show M = max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
      ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) by rfl,
      mul_max_of_nonneg _ _ (div_nonneg (Real.rpow_nonneg hT0.le _) hrx.2.le), hscale1, hscale2]
  have hpaid := largePair_two_endpoint_bound hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left henv (div_nonneg (Real.rpow_nonneg hT0.le (p - 2)) hrx.2.le)
  have hstep : (T ^ (p - 2) * (L0 - U * (x + y)) ^ 2) / largePairR p r C κ T ≤
      ((T ^ (p - 2) / largePairR p r C κ T) * M) * Z := by
    convert! hm using 1 <;> ring
  rw [hscale] at hstep
  have hfinal := hstep.trans (mul_le_mul_of_nonneg_right hpaid hZ)
  have hh := (div_le_iff₀ hrx.2).1 hfinal
  convert! hh using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private noncomputable def largePairVector (p T x y : ℝ) : Fin 3 → ℝ :=
  ![largePairB p T, T * x, T * y]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The actual signed large-pair row is a unit three-vector. -/
private theorem largePairVector_norm {p T x y : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hunit : |x| ^ p + |y| ^ p = 1) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (largePairVector p T x y) = 1 := by
  have hb := largePairB_pos hp hT hT1
  have hsum : largePairB p T ^ p + (T * |x|) ^ p + (T * |y|) ^ p = 1 := by
    rw [Real.mul_rpow hT.le (abs_nonneg x), Real.mul_rpow hT.le (abs_nonneg y),
      largePairB_rpow hp hT hT1]
    nlinarith only [congrArg (fun z : ℝ => T ^ p * z) hunit]
  simp only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, largePairVector, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_of_pos hb, abs_mul, abs_of_pos hT, hsum, Real.one_rpow]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem gradient_nonneg_base {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    _root_.HlawkaSchatten.powerGradient p a = a ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient, abs_of_nonneg ha,
    ← Real.rpow_add_one' ha (show p - 2 + 1 ≠ 0 by linarith only [hp])]
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The actual forward norm support defect has the original unseparated angular formula. -/
private theorem largePair_forward_defect {p r C T x y : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hT : 0 < T) (hT1 : T < 1) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairVector p T x y) (largePairReference r C) =
      1 - C ^ (p - 1) * largePairB p T - (r * C) ^ (p - 1) * T * (x + y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  rw [normSupportDefect, largePairVector_norm hp0 hT hT1 hunit, largePairReference_norm hp0 hr hCeq]
  simp only [div_one, largePairVector, largePairReference, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [gradient_nonneg_base hp hC.le, gradient_nonneg_base hp (mul_nonneg hr hC.le)]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The actual reverse norm support defect retains the signed dual off-axis row. -/
private theorem largePair_reverse_defect {p r C T x y : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hT : 0 < T) (hT1 : T < 1) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairReference r C) (largePairVector p T x y) =
      1 - C * largePairB p T ^ (p - 1) -
        T ^ (p - 1) * r * C * (_root_.HlawkaSchatten.powerGradient p x + _root_.HlawkaSchatten.powerGradient p y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb := largePairB_pos hp0 hT hT1
  rw [normSupportDefect, largePairReference_norm hp0 hr hCeq, largePairVector_norm hp0 hT hT1 hunit]
  simp only [div_one, largePairVector, largePairReference, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [gradient_nonneg_base hp hb.le, powerGradient_mul_of_pos p x hT, powerGradient_mul_of_pos p y hT]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem unit_pair_large_chart {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) (hT : 0 < pairOffNorm p v) :
    |v 1/pairOffNorm p v|^p+|v 2/pairOffNorm p v|^p = 1 ∧
      v = largePairVector p (pairOffNorm p v) (v 1/pairOffNorm p v) (v 2/pairOffNorm p v) := by
  have ht := pairOffNorm_rpow hp v
  have hd := unit_pair_chart_data hp v hv hb
  have hunit : |v 1/pairOffNorm p v|^p+|v 2/pairOffNorm p v|^p = 1 := by
    rw [abs_div, abs_div, abs_of_pos hT,
      Real.div_rpow (abs_nonneg _) hT.le, Real.div_rpow (abs_nonneg _) hT.le, ← add_div, ← ht.2]
    exact div_self (Real.rpow_pos_of_pos hT p).ne'
  refine ⟨hunit, ?_⟩
  ext m
  fin_cases m
  · exact hd.2.1
  · change v 1 = pairOffNorm p v*(v 1/pairOffNorm p v)
    field_simp [hT.ne']
  · change v 2 = pairOffNorm p v*(v 2/pairOffNorm p v)
    field_simp [hT.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The full actual physical large-pair comparison follows from the original two endpoint values. -/
private theorem normSupportDefect_large_pair_sq_le {p r C κ V T x y : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairVector p T x y) (largePairReference r C) ^ 2 ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) *
        normSupportDefect p (largePairReference r C) (largePairVector p T x y) *
        ((T * x - largePairB p T * r) ^ 2 + (T * y - largePairB p T * r) ^ 2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  have hp2 : 2 ≤ p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTV, hVU]
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  let D := max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V)
  let F := (1 - C ^ (p - 1) * largePairB p T) / T ^ p -
    (C * (r / T)) ^ (p - 1) * (x + y)
  let Z := (x - largePairV p r T) ^ 2 + (y - largePairV p r T) ^ 2
  let Zphys := (T * x - largePairB p T * r) ^ 2 + (T * y - largePairB p T * r) ^ 2
  have hTP : T ^ p = T ^ (p - 1) * T := by
    rw [← Real.rpow_add_one hT0.ne']
    congr 1
    ring
  have hF : normSupportDefect p (largePairVector p T x y) (largePairReference r C) = T ^ p * F := by
    rw [largePair_forward_defect hp1 hr.le hCeq hT0 hT1 hunit]
    dsimp only [F]
    rw [Real.mul_rpow hr.le hC.le, Real.mul_rpow hC.le (div_nonneg hr.le hT0.le),
      Real.div_rpow hr.le hT0.le, hTP]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hR : T ^ p * largePairR p r C κ T ≤
      normSupportDefect p (largePairReference r C) (largePairVector p T x y) := by
    have hu := (largePair_unit_offaxis hp2 hunit).2.1
    rw [← hκeq] at hu
    have hh := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT0.le (p - 1)) hr.le) hC.le)
    have he : T ^ p * largePairR p r C κ T =
        1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1) := by
      unfold largePairR
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hT0 p).ne'
    rw [he, largePair_reverse_defect hp1 hr.le hCeq hT0 hT1 hunit]
    nlinarith only [hh]
  have hD : 0 ≤ D := by
    apply le_trans _ (le_max_left _ _)
    unfold largePairK1
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) _)
      (sq_nonneg _)) (mul_nonneg hRQ.le (sq_nonneg _))
  have hpow : T ^ (p + 2) * T ^ (p - 2) = (T ^ p) ^ 2 := by
    rw [← Real.rpow_add hT0, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    ring
  have hplus : T ^ (p + 2) = T ^ p * T ^ (2 : ℕ) := by
    rw [Real.rpow_add hT0, Real.rpow_two]
  have hz : T ^ 2 * Z = Zphys := by
    dsimp only [Z, Zphys, largePairV]
    field_simp [hT0.ne']
    <;> ring
  have hresponse := largePair_unit_response hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV hunit
  change T ^ (p - 2) * F ^ 2 ≤ D * largePairR p r C κ T * Z at hresponse
  have hm := mul_le_mul_of_nonneg_left hresponse (Real.rpow_nonneg hT0.le (p + 2))
  have hleft : T ^ (p + 2) * (T ^ (p - 2) * F ^ 2) = (T ^ p * F) ^ 2 := by
    rw [← mul_assoc, hpow]
    ring
  have hright : T ^ (p + 2) * (D * largePairR p r C κ T * Z) =
      D * (T ^ p * largePairR p r C κ T) * Zphys := by
    rw [hplus, ← hz]
    ring
  rw [hleft, hright, ← hF] at hm
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hD)
    (show 0 ≤ Zphys from add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hm.trans hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Actual own-length scaling keeps the reverse defect's own norm and the whole physical error. -/
private theorem normSupportDefect_large_pair_scaled_sq_le {p r C κ V T x y n m : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1)
    (hn : 0 < n) (hm : 0 < m) :
    normSupportDefect p (n • largePairVector p T x y) (m • largePairReference r C) ^ 2 ≤
      (max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) / m) *
        normSupportDefect p (m • largePairReference r C) (n • largePairVector p T x y) *
        ((n * (T * x - largePairB p T * r)) ^ 2 + (n * (T * y - largePairB p T * r)) ^ 2) := by
  have hbase := normSupportDefect_large_pair_sq_le hp hpU hr hrU hCeq hκeq hV hVU
    hRQ hdQ hguard hLU hT hTV hunit
  have hpaid := mul_le_mul_of_nonneg_left hbase (sq_nonneg n)
  rw [normSupportDefect_pos_smul (by linarith only [hp] : 0 < p) hn hm,
    normSupportDefect_pos_smul (by linarith only [hp] : 0 < p) hm hn]
  convert! hpaid using 1 <;> field_simp [hm.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.solution {p r C V n m : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ 17/4) (hr : 0 < r) (hrU : r < 3/20)
    (hCeq : C = (1+2*r^p)^(-1/p)) (hV : (17/25 : ℝ) ≤ V) (hVU : V ≤ 7/10)
    (hRQ : 0 < largePairR p r C ((2 : ℝ)^(1/p)) (3/10))
    (hdQ : 0 < largePairD p r ((2 : ℝ)^(1/p)) (3/10))
    (hguard : 2*r^(p-1) ≤ (2 : ℝ)^(1/p)*C*(3/10 : ℝ)^(p-1))
    (hLU : largePairL p r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0)
    (hTQ : (3/10 : ℝ) ≤ pairOffNorm p v) (hTV : pairOffNorm p v ≤ V)
    (hn : 0 < n) (hm : 0 < m) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (max (largePairK1 p r C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p r C ((2 : ℝ)^(1/p)) V)/m)*
      normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT : 0 < pairOffNorm p v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/10) hTQ
  have hc := unit_pair_large_chart hp0 v hv hb hT
  have hd := unit_pair_chart_data hp0 v hv hb
  have hs := normSupportDefect_large_pair_scaled_sq_le hp hpU hr hrU hCeq rfl hV hVU
    hRQ hdQ hguard hLU hTQ hTV hc.1 hn hm
  have h1 : pairOffNorm p v*(v 1/pairOffNorm p v)-largePairB p (pairOffNorm p v)*r = v 1-r*v 0 := by
    rw [← hd.2.1]
    field_simp [hT.ne']
    <;> ring
  have h2 : pairOffNorm p v*(v 2/pairOffNorm p v)-largePairB p (pairOffNorm p v)*r = v 2-r*v 0 := by
    rw [← hd.2.1]
    field_simp [hT.ne']
    <;> ring
  rw [h1, h2, ← hc.2] at hs
  exact hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
