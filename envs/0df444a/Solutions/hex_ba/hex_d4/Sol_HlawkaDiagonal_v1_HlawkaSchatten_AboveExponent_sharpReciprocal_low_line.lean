-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_low_line
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:55:13.153068+00:00
-- url     : https://prove2.me/submissions/fac8656a-2cf5-431c-8013-e04ee06f8714

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
import Theorems.hex_a8.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_criticalExponent_mem_drift_interval
import Theorems.hex_92.hex_8d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_initial_slope_strict
import Theorems.hex_22.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_upperCurve
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem quadratic_nonneg_between {A B C lo hi x : ℝ} (hA : A ≤ 0)
    (hwidth : lo < hi) (hx : x ∈ Set.Icc lo hi)
    (hlo : 0 ≤ A * lo ^ 2 + B * lo + C) (hhi : 0 ≤ A * hi ^ 2 + B * hi + C) :
    0 ≤ A * x ^ 2 + B * x + C := by
  have hfirst := mul_nonneg (sub_nonneg.mpr hx.2) hlo
  have hlast := mul_nonneg (sub_nonneg.mpr hx.1) hhi
  have hmiddle := mul_nonneg (mul_nonneg (neg_nonneg.mpr hA) (sub_pos.mpr hwidth).le)
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  have hid : (hi - lo) * (A * x ^ 2 + B * x + C) =
      (hi - x) * (A * lo ^ 2 + B * lo + C) +
      (x - lo) * (A * hi ^ 2 + B * hi + C) + (-A) * (hi - lo) * (x - lo) * (hi - x) := by ring
  have hscaled : 0 ≤ (hi - lo) * (A * x ^ 2 + B * x + C) := by
    rw [hid]
    nlinarith only [hfirst, hlast, hmiddle]
  exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hwidth)).mp hscaled
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem low_curve_line {p : ℝ} (hlo : (14 / 5 : ℝ) ≤ p) (hhi : p ≤ 3) :
    actualReciprocalUpperCurve p ≤ 1 - (57 / 200 : ℝ) * (p - 271 / 100) := by
  let s := p - 1
  have hs : 0 < s := by dsimp only [s]; linarith only [hlo]
  have hslo : (9 / 5 : ℝ) ≤ s := by dsimp only [s]; linarith only [hlo]
  have hshi : s ≤ 2 := by dsimp only [s]; linarith only [hhi]
  have hbranch : p - 1 ≤ (11 / 5 : ℝ) := by linarith only [hhi]
  by_cases hfirst : p - 1 ≤ 19 / 10
  · have hq := quadratic_nonneg_between (A := -(57 / 200 : ℝ))
      (B := 1 + (57 / 200 : ℝ) * (171 / 100) - 25729 / 57500) (C := -(435461 / 460000 : ℝ))
      (by norm_num) (by norm_num : (9 / 5 : ℝ) < 19 / 10)
      ⟨hslo, hfirst⟩ (by norm_num) (by norm_num)
    rw [actualReciprocalUpperCurve, if_pos hfirst]
    have he : reciprocalCurveAffine (41 / 24) (19 / 10) (626 / 625) (9457 / 10000) p =
        (25729 / 57500 : ℝ) + (435461 / 460000) / s := by
      dsimp only [reciprocalCurveAffine, s]
      norm_num
      ring
    rw [he]
    have hh : (435461 / 460000 : ℝ) / s ≤
        1 - (57 / 200 : ℝ) * (p - 271 / 100) - 25729 / 57500 := by
      apply (div_le_iff₀ hs).mpr
      dsimp only [s] at hq ⊢
      nlinarith only [hq]
    linarith only [hh]
  · have hq := quadratic_nonneg_between (A := -(57 / 200 : ℝ))
      (B := 1 + (57 / 200 : ℝ) * (171 / 100) - 10111 / 30000) (C := -(17347 / 15000 : ℝ))
      (by norm_num) (by norm_num : (19 / 10 : ℝ) < 2)
      ⟨(lt_of_not_ge hfirst).le, hshi⟩ (by norm_num) (by norm_num)
    rw [actualReciprocalUpperCurve, if_neg hfirst, if_pos hbranch]
    have he : reciprocalCurveAffine (19 / 10) (11 / 5) (9457 / 10000) (8627 / 10000) p =
        (10111 / 30000 : ℝ) + (17347 / 15000) / s := by
      dsimp only [reciprocalCurveAffine, s]
      norm_num
      ring
    rw [he]
    have hh : (17347 / 15000 : ℝ) / s ≤
        1 - (57 / 200 : ℝ) * (p - 271 / 100) - 10111 / 30000 := by
      apply (div_le_iff₀ hs).mpr
      dsimp only [s] at hq ⊢
      nlinarith only [hq]
    linarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The original low straight line bounds the actual attained reciprocal on the entire original interval. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    sharpReciprocal p ≤ 1 - (57 / 200 : ℝ) * (p - 271 / 100) := by
  by_cases hsmall : p ≤ 14 / 5
  · by_cases hp271 : p ≤ 271 / 100
    · have h := (sharpReciprocal_pos_and_lt_one hp).2
      nlinarith only [h, hp271]
    · have ha : 0 < criticalExponent := by linarith only [two_lt_criticalExponent]
      have hp0 : 0 < p := ha.trans hp
      have hcrit := criticalExponent_mem_drift_interval.2
      have hinv : 1 / (271 / 100 : ℝ) ≤ 1 / criticalExponent :=
        one_div_le_one_div_of_le ha hcrit.le
      have hpm := mul_le_mul_of_nonneg_left hinv hp0.le
      have hcoef : (57 / 200 : ℝ) * p ≤ (549 / 250 : ℝ) / (271 / 100 : ℝ) := by
        nlinarith only [hsmall]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (le_of_not_ge hp271))
      have hid : p * (1 / criticalExponent - 1 / p) = p * (1 / criticalExponent) - 1 := by
        field_simp [hp0.ne']
      have hlinear : (57 / 200 : ℝ) * (p - 271 / 100) ≤
          (549 / 250 : ℝ) * (1 / criticalExponent - 1 / p) := by
        apply (mul_le_mul_iff_left₀ hp0).mp
        nlinarith only [hpm, hmul, hid]
      have hslope := sharpReciprocal_initial_slope_strict hp
      linarith only [hlinear, hslope]
  · exact (sharpReciprocal_le_upperCurve hp (by linarith only [hp3])).trans
      (low_curve_line (le_of_not_ge hsmall) hp3)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
