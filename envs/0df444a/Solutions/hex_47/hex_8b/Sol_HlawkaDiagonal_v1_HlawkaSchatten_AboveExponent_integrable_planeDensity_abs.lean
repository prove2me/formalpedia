-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.integrable_planeDensity_abs
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:58.518803+00:00
-- url     : https://prove2.me/submissions/2e758d54-d3b5-40a8-9064-fc97bca372e1

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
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
open MeasureTheory
private theorem density_nonneg {p : ℝ} (hp : 2 < p) (t : ℝ) :
    0 ≤ planeDensity p t := by
  unfold planeDensity
  have : 0 ≤ (p - 1) / 2 := by linarith
  exact mul_nonneg (mul_nonneg this (Real.rpow_nonneg (abs_nonneg t) _))
    (Real.rpow_nonneg (by positivity) _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
private theorem density_le_unit {p : ℝ} (hp : 2 < p) (t : ℝ) (ht : |t| ≤ 1) :
    planeDensity p t ≤ (p - 1) / 2 := by
  have hp0 : 0 < p := by linarith
  have hq : 1 / p - 2 ≤ 0 := by
    have : 1 / p < 1 := (div_lt_one hp0).2 (by linarith)
    linarith
  have hv := Real.rpow_le_one (abs_nonneg t) ht (by linarith : 0 ≤ p - 2)
  have hb : 1 ≤ 1 + |t| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg t) p]
  have hw := Real.rpow_le_one_of_one_le_of_nonpos hb hq
  have hC : 0 ≤ (p - 1) / 2 := by linarith
  calc
    planeDensity p t = ((p - 1) / 2) *
      (|t| ^ (p - 2) * (1 + |t| ^ p) ^ (1 / p - 2)) := by unfold planeDensity; ring
    _ ≤ ((p - 1) / 2) * (1 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv hw (by positivity) zero_le_one) hC
    _ = _ := by ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
private theorem density_le_tail {p : ℝ} (hp : 2 < p) (t : ℝ) (ht : 1 ≤ |t|) :
    planeDensity p t ≤ ((p - 1) / 2) * |t| ^ (-p - 1) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < |t| := by linarith
  have hq : 1 / p - 2 ≤ 0 := by
    have : 1 / p < 1 := (div_lt_one hp0).2 (by linarith)
    linarith
  have hb : |t| ^ p ≤ 1 + |t| ^ p := by linarith
  have hw := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ha p) hb hq
  have hC : 0 ≤ (p - 1) / 2 := by linarith
  have he : p - 2 + p * (1 / p - 2) = -p - 1 := by field_simp [hp0.ne']; ring
  calc
    planeDensity p t = ((p - 1) / 2) *
      (|t| ^ (p - 2) * (1 + |t| ^ p) ^ (1 / p - 2)) := by unfold planeDensity; ring
    _ ≤ ((p - 1) / 2) * (|t| ^ (p - 2) * (|t| ^ p) ^ (1 / p - 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) hC
    _ = _ := by rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha, he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
private theorem plane_kernel_bound {p : ℝ} (hp : 2 < p) (x y t : ℝ) :
    |x - t * y| * planeDensity p t ≤
      ((p - 1) * (|x| + |y|)) * (1 + t ^ 2)⁻¹ := by
  let B := |x| + |y|
  let C := (p - 1) / 2
  let f := |x - t * y| * planeDensity p t
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hf0 : 0 ≤ f := mul_nonneg (abs_nonneg _) (density_nonneg hp t)
  have hD : 0 < 1 + t ^ 2 := by positivity
  change f ≤ ((p - 1) * B) / (1 + t ^ 2)
  apply (le_div_iff₀ hD).2
  have hK : (p - 1) * B = 2 * (C * B) := by dsimp [C]; ring
  rw [hK]
  by_cases ht : |t| ≤ 1
  · have hs : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have hl : |x - t * y| ≤ B := by
      calc
        _ ≤ |x| + |t * y| := by
          simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le x 0 (t * y))
        _ = |x| + |t| * |y| := by rw [abs_mul]
        _ ≤ B := by dsimp [B]; nlinarith [abs_nonneg y]
    have hf : f ≤ C * B := by
      calc
        f ≤ B * C := mul_le_mul hl (density_le_unit hp t ht) (density_nonneg hp t) hB
        _ = C * B := by ring
    calc
      f * (1 + t ^ 2) ≤ (C * B) * (1 + t ^ 2) :=
        mul_le_mul_of_nonneg_right hf hD.le
      _ ≤ (C * B) * 2 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hB)
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := le_of_lt (lt_of_not_ge ht)
    have ha : 0 < |t| := by linarith
    have hs : 1 ≤ |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1)]
    have hl : |x - t * y| ≤ B * |t| := by
      calc
        _ ≤ |x| + |t * y| := by
          simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le x 0 (t * y))
        _ = |x| + |t| * |y| := by rw [abs_mul]
        _ ≤ B * |t| := by dsimp [B]; nlinarith [abs_nonneg x]
    have hpw : |t| * |t| ^ (-p - 1) = |t| ^ (-p) := by
      calc
        _ = |t| ^ (1 : ℝ) * |t| ^ (-p - 1) := by rw [Real.rpow_one]
        _ = |t| ^ (1 + (-p - 1)) := (Real.rpow_add ha _ _).symm
        _ = _ := by congr 1; ring
    have hf : f ≤ (C * B) * |t| ^ (-2 : ℝ) := by
      calc
        f ≤ (B * |t|) * (C * |t| ^ (-p - 1)) :=
          mul_le_mul hl (density_le_tail hp t ht1) (density_nonneg hp t)
            (mul_nonneg hB ha.le)
        _ = (C * B) * (|t| * |t| ^ (-p - 1)) := by ring
        _ = (C * B) * |t| ^ (-p) := by rw [hpw]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (mul_nonneg hC hB)
    have hinv : |t| ^ (-2 : ℝ) = (|t| ^ 2)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two]
    have hsq : 0 < |t| ^ 2 := sq_pos_of_pos ha
    have hfA : f * |t| ^ 2 ≤ C * B := by
      apply (le_div_iff₀ hsq).mp
      simpa only [hinv, div_eq_mul_inv] using hf
    have hfle : f ≤ C * B := by
      have hh := mul_nonneg hf0 (sub_nonneg.mpr hs)
      nlinarith only [hh, hfA]
    rw [← sq_abs t]
    nlinarith only [hfle, hfA]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
private theorem continuous_plane_kernel {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    Continuous (fun t : ℝ => |x - t * y| * planeDensity p t) := by
  have hP : Continuous (fun t : ℝ => |t| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hV : Continuous (fun t : ℝ => |t| ^ (p - 2)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hbase : Continuous (fun t : ℝ => 1 + |t| ^ p) := continuous_const.add hP
  have hR : Continuous (fun t : ℝ => (1 + |t| ^ p) ^ (1 / p - 2)) :=
    hbase.rpow_const (fun t => Or.inl (by positivity : (1 + |t| ^ p) ≠ 0))
  have hd : Continuous (planeDensity p) := by
    unfold planeDensity
    exact (continuous_const.mul hV).mul hR
  exact (continuous_const.sub (continuous_id.mul continuous_const)).abs.mul hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
theorem _root_.solution {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    Integrable (fun t : ℝ => |x - t * y| * planeDensity p t) := by
  have hg : Integrable (fun t : ℝ =>
      ((p - 1) * (|x| + |y|)) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hg.mono' (continuous_plane_kernel hp x y).aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (abs_nonneg _) (density_nonneg hp t))]
  exact plane_kernel_bound hp x y t
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
