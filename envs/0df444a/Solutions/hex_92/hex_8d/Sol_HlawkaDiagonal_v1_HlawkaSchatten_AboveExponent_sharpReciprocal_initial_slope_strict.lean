-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_initial_slope_strict
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:26:02.335501+00:00
-- url     : https://prove2.me/submissions/05487d14-38cc-4ed1-bb46-0c4042f230e9

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_cb.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_gapQuotient
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_7f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_pairGapSum
import Theorems.hex_6a.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_tripleGap
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The single trial at one is available for every exponent above one. -/
private theorem sharpReciprocal_le_trial_one {p : ℝ} (hp : 1 < p) :
    sharpReciprocal p ≤ 3 * (1 - (3 : ℝ) ^ (-(1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hA : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA]
  have hB : _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p 1 = 2 := by
    simp only [_root_.HlawkaSchatten.DiagonalConstruction.cyclicB, sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    simpa only [one_div] using Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'
  have hD : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX 1) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY 1) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ 1) := by
    rw [cyclic_tripleGap hp0 (by norm_num), hA]
    norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
    linarith only [hroot]
  apply (sharpReciprocal_le_gapQuotient hp _ _ _ hD).trans_eq
  rw [gapQuotient, cyclic_pairGapSum (by norm_num), cyclic_tripleGap hp0 (by norm_num),
    hA, hB, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
  field_simp
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The logarithmic threshold identity gives an exponential initial reserve. -/
private theorem sharpReciprocal_initial_exponential {p : ℝ} (hp : criticalExponent ≤ p) :
    2 * (Real.exp ((1 / criticalExponent - 1 / p) * Real.log 3) - 1) ≤
      1 - sharpReciprocal p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hthreshold : (1 / criticalExponent) * Real.log 3 = Real.log (3 / 2 : ℝ) := by
    unfold criticalExponent
    field_simp [hlog3]
  have hexp : Real.exp ((1 / criticalExponent - 1 / p) * Real.log 3) =
      (3 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / p)) := by
    rw [sub_mul, hthreshold, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [mul_neg, Real.exp_neg]
    ring
  rw [hexp]
  linarith only [sharpReciprocal_le_trial_one hp1]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The tangent bound for the exponential includes the critical endpoint. -/
private theorem sharpReciprocal_initial_slope {p : ℝ} (hp : criticalExponent ≤ p) :
    2 * (1 / criticalExponent - 1 / p) * Real.log 3 ≤ 1 - sharpReciprocal p := by
  have hexp := Real.add_one_le_exp ((1 / criticalExponent - 1 / p) * Real.log 3)
  have h := sharpReciprocal_initial_exponential hp
  nlinarith only [hexp, h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The rational strict slope is used only strictly above the critical exponent. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) :
    (549 / 250 : ℝ) * (1 / criticalExponent - 1 / p) < 1 - sharpReciprocal p := by
  have hcrit : 0 < criticalExponent := by linarith [two_lt_criticalExponent]
  have hdiff : 0 < 1 / criticalExponent - 1 / p :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hcrit hp)
  have hlog : (549 / 500 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h := sharpReciprocal_initial_slope hp.le
  have hm := mul_lt_mul_of_pos_right hlog hdiff
  nlinarith only [h, hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
