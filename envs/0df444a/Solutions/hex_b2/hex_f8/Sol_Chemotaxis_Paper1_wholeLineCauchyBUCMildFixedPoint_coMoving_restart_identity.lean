-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:42:19.33877+00:00
-- url     : https://prove2.me/submissions/ff09e8db-dd81-40b9-becc-fc520f920fb9

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
/-- Exact recent-window restart equation for the canonical physical BUC
fixed point.  Unlike a second local fixed-point construction, this identity
uses the semigroup cocycle directly and therefore keeps the original source
trajectory on the interval `[a,a+h]`. -/
theorem wholeLineCauchyBUCMildFixedPoint_restart_identity
    (p : CMParams) {M T a h : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hh : 0 < h) (hah : a + h ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hh.le).trans hah⟩
    let zah : Set.Icc (0 : ℝ) T :=
      ⟨a + h, (add_pos ha hh).le, hah⟩
    U zah = wholeLineCauchyHeatBUCTotal h (U za) +
      (-p.χ) • (∫ s in a..(a + h),
        wholeLineCauchyGradientBUCIntegrand p hM hT U (a + h) s) +
      ∫ s in a..(a + h),
        wholeLineCauchyValueBUCIntegrand p hM hT U (a + h) s := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let za : Set.Icc (0 : ℝ) T :=
    ⟨a, ha.le, (le_add_of_nonneg_right hh.le).trans hah⟩
  let zah : Set.Icc (0 : ℝ) T :=
    ⟨a + h, (add_pos ha hh).le, hah⟩
  have hUa : U za =
      wholeLineCauchyHeatBUCTotal a u₀ +
        (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U a +
        wholeLineCauchyValueDuhamelBUC p hM hT U a := by
    have hfix := congrArg (fun W : WholeLineBUCTrajectory T => W za)
      (wholeLineCauchyBUCMildFixedPoint_eq_mildMap
        p hM hT u₀ hsmall)
    simpa [U, za, wholeLineCauchyBUCMildMap] using hfix
  have hUah : U zah =
      wholeLineCauchyHeatBUCTotal (a + h) u₀ +
        (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U (a + h) +
        wholeLineCauchyValueDuhamelBUC p hM hT U (a + h) := by
    have hfix := congrArg (fun W : WholeLineBUCTrajectory T => W zah)
      (wholeLineCauchyBUCMildFixedPoint_eq_mildMap
        p hM hT u₀ hsmall)
    simpa [U, zah, wholeLineCauchyBUCMildMap] using hfix
  have hGrestart := wholeLineCauchyGradientDuhamelBUC_restart_fixedPoint
    p hM hT u₀ hsmall ha
    ((le_add_of_nonneg_right hh.le).trans hah) hh
    (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstrip
  have hRrestart := wholeLineCauchyValueDuhamelBUC_restart
    p hM hT U ha hh
  have heat_add (v w : WholeLineBUC) :
      wholeLineCauchyHeatBUCTotal h (v + w) =
        wholeLineCauchyHeatBUCTotal h v +
          wholeLineCauchyHeatBUCTotal h w := by
    simp only [wholeLineCauchyHeatBUCTotal, dif_pos hh]
    change wholeLineCauchyHeatBUCCLM h hh (v + w) =
      wholeLineCauchyHeatBUCCLM h hh v +
        wholeLineCauchyHeatBUCCLM h hh w
    exact map_add (wholeLineCauchyHeatBUCCLM h hh) v w
  have heat_smul (q : ℝ) (v : WholeLineBUC) :
      wholeLineCauchyHeatBUCTotal h (q • v) =
        q • wholeLineCauchyHeatBUCTotal h v := by
    simp only [wholeLineCauchyHeatBUCTotal, dif_pos hh]
    change wholeLineCauchyHeatBUCCLM h hh (q • v) =
      q • wholeLineCauchyHeatBUCCLM h hh v
    exact map_smul (wholeLineCauchyHeatBUCCLM h hh) q v
  have hheatUa : wholeLineCauchyHeatBUCTotal h (U za) =
      wholeLineCauchyHeatBUCTotal (a + h) u₀ +
        (-p.χ) • wholeLineCauchyHeatBUCTotal h
          (wholeLineCauchyGradientDuhamelBUC p hM hT U a) +
        wholeLineCauchyHeatBUCTotal h
          (wholeLineCauchyValueDuhamelBUC p hM hT U a) := by
    rw [hUa, heat_add, heat_add, heat_smul]
    rw [wholeLineCauchyHeatBUCTotal_add_time hh ha]
    simp [add_comm]
  rw [hUah, hGrestart, hRrestart, hheatUa]
  module
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
open Chemotaxis

theorem solution
    (p : CMParams) {M T a h c x : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hh : 0 < h) (hah : a + h ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hh.le).trans hah⟩
    let zah : Set.Icc (0 : ℝ) T :=
      ⟨a + h, (add_pos ha hh).le, hah⟩
    (U zah).1 (x + c * (a + h)) =
      movingFrameHeatOp c h
        (fun y => (U za).1 (y + c * a)) x +
      (-p.χ) * (∫ s in a..(a + h),
        movingFrameHeatGradOp c (a + h - s)
          (wholeLineCauchyCoMovingFluxSource p c hM hT U s) x) +
      ∫ s in a..(a + h),
        movingFrameHeatOp c (a + h - s)
          (wholeLineCauchyCoMovingReactionSource p c hM hT U s) x := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let za : Set.Icc (0 : ℝ) T :=
    ⟨a, ha.le, (le_add_of_nonneg_right hh.le).trans hah⟩
  let zah : Set.Icc (0 : ℝ) T :=
    ⟨a + h, (add_pos ha hh).le, hah⟩
  let X : ℝ := x + c * (a + h)
  have hrestart := wholeLineCauchyBUCMildFixedPoint_restart_identity
    p hM hT u₀ hsmall ha hh hah hstrip
  dsimp only at hrestart
  have hpoint := congrArg (fun w : WholeLineBUC => w.1 X) hrestart
  have htarget0 : 0 ≤ a + h := (add_pos ha hh).le
  have hGfull := wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
    p hM hT U htarget0
  have hGint : IntervalIntegrable
      (wholeLineCauchyGradientBUCIntegrand p hM hT U (a + h))
      volume a (a + h) := by
    apply hGfull.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le),
      Set.uIcc_of_le htarget0]
    exact Set.Icc_subset_Icc_left ha.le
  have hRfull := wholeLineCauchyValueBUCIntegrand_intervalIntegrable
    p hM hT U htarget0
  have hRint : IntervalIntegrable
      (wholeLineCauchyValueBUCIntegrand p hM hT U (a + h))
      volume a (a + h) := by
    apply hRfull.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le),
      Set.uIcc_of_le htarget0]
    exact Set.Icc_subset_Icc_left ha.le
  change (U zah).1 X =
      (wholeLineCauchyHeatBUCTotal h (U za)).1 X +
        (-p.χ) *
          (∫ s in a..(a + h),
            wholeLineCauchyGradientBUCIntegrand p hM hT U (a + h) s).1 X +
        (∫ s in a..(a + h),
          wholeLineCauchyValueBUCIntegrand p hM hT U (a + h) s).1 X
    at hpoint
  rw [wholeLineBUC_intervalIntegral_apply hGint X,
    wholeLineBUC_intervalIntegral_apply hRint X] at hpoint
  have hhom :
      (wholeLineCauchyHeatBUCTotal h (U za)).1 X =
        movingFrameHeatOp c h
          (fun y => (U za).1 (y + c * a)) x := by
    have htotal : wholeLineCauchyHeatBUCTotal h (U za) =
        wholeLineCauchyHeatBUC h hh (U za) := by
      simp [wholeLineCauchyHeatBUCTotal, hh]
    rw [htotal]
    rw [wholeLineCauchyHeatBUC_apply]
    unfold movingFrameHeatOp
    rw [show X = (x + c * h) + c * a by
      dsimp [X]
      ring]
    exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
      h (c * a) (U za).1 (x + c * h)
  have hGmove :
      (∫ s in a..(a + h),
        (wholeLineCauchyGradientBUCIntegrand p hM hT U (a + h) s).1 X) =
      ∫ s in a..(a + h),
        movingFrameHeatGradOp c (a + h - s)
          (wholeLineCauchyCoMovingFluxSource p c hM hT U s) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (a + h)] with s hne hs
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hh.le)] at hs
    have hlag : 0 < a + h - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    unfold wholeLineCauchyGradientBUCIntegrand
    have htotal : wholeLineCauchyHeatGradientBUCTotal (a + h - s)
          (wholeLineCauchyFluxSourceTrajectory p hM hT U s) =
        wholeLineCauchyHeatGradientBUC (a + h - s) hlag
          (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
      simp [wholeLineCauchyHeatGradientBUCTotal, hlag]
    rw [htotal]
    rw [wholeLineCauchyHeatGradientBUC_apply]
    unfold movingFrameHeatGradOp wholeLineCauchyCoMovingFluxSource
    rw [show X = (x + c * (a + h - s)) + c * s by
      dsimp [X]
      ring]
    exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
      (a + h - s) (c * s)
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
        (x + c * (a + h - s))
  have hRmove :
      (∫ s in a..(a + h),
        (wholeLineCauchyValueBUCIntegrand p hM hT U (a + h) s).1 X) =
      ∫ s in a..(a + h),
        movingFrameHeatOp c (a + h - s)
          (wholeLineCauchyCoMovingReactionSource p c hM hT U s) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (a + h)] with s hne hs
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hh.le)] at hs
    have hlag : 0 < a + h - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    unfold wholeLineCauchyValueBUCIntegrand
    have htotal : wholeLineCauchyHeatBUCTotal (a + h - s)
          (wholeLineCauchyReactionSourceTrajectory p hM hT U s) =
        wholeLineCauchyHeatBUC (a + h - s) hlag
          (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
      simp [wholeLineCauchyHeatBUCTotal, hlag]
    rw [htotal]
    rw [wholeLineCauchyHeatBUC_apply]
    unfold movingFrameHeatOp wholeLineCauchyCoMovingReactionSource
    rw [show X = (x + c * (a + h - s)) + c * s by
      dsimp [X]
      ring]
    exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
      (a + h - s) (c * s)
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1
        (x + c * (a + h - s))
  rw [hhom, hGmove, hRmove] at hpoint
  simpa [U, za, zah, X, smul_eq_mul] using hpoint
