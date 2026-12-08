-- Prove2me | solution 1 for Noba2018.Periodic.profileAtPositiveBarrierSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:06.371188+00:00
-- url     : https://prove2.me/submissions/bcf2a61e-4622-47a8-9def-c70948a7593a

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

private theorem wbarNonpositive (V : ℝ → ℝ) (hV : ∀ s < 0, V s = 0) (x : ℝ) (hx : x ≤ 0) :
    Wbar V x = 0 := by
  unfold Wbar
  rw [intervalIntegral.integral_of_ge hx,integral_Ioc_eq_integral_Ioo]
  have hz : (∫ s in Ioo x (0 : ℝ), V s) = 0 :=
    (setIntegral_congr_fun measurableSet_Ioo (fun s hs => hV s hs.2)).trans (integral_zero ℝ ℝ)
  rw [hz,neg_zero]

open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- At a positive barrier the excess convolution and the primitive term
cancel to first order. This does not require differentiating the shifted
scale or joining any higher-order jet. -/
private theorem barrierCorrectionSlope (W V : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hWm : MonotoneOn W (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (hVp : ∀ s ≥ 0, 0 ≤ V s) (hV0 : ∀ s < 0, V s = 0) :
    HasDerivAt (fun x => Noba2018.Periodic.convolution W V b x-W b*Wbar V (x-b)) 0 b := by
  let Q (x : ℝ) := Noba2018.Periodic.convolution W V b x-W b*Wbar V (x-b)
  have hlo (x : ℝ) (hx : x ≤ b) : Q x = 0 := by
    simp [Q,Noba2018.Periodic.convolution,if_pos hx,wbarNonpositive V hV0 (x-b) (sub_nonpos.mpr hx)]
  have hhi (x : ℝ) (hx : b < x) :
      0 ≤ Q x ∧ Q x ≤ (x-b)*(V (x-b)*(W x-W b)) := by
    let d := x-b
    let f (u : ℝ) := V u*(W (x-u)-W b)
    have hd : 0 < d := sub_pos.mpr hx
    have hcV : ContinuousOn V (uIcc (0 : ℝ) d) := by
      rw [uIcc_of_le hd.le]; exact hVc.mono Icc_subset_Ici_self
    have hb' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) d) : b ≤ x-u := by
      dsimp [d] at hu
      linarith [hu.2]
    have hcW : ContinuousOn (fun u : ℝ => W (x-u)) (uIcc (0 : ℝ) d) := by
      rw [uIcc_of_le hd.le]
      exact hWc.comp ((continuous_const.sub continuous_id).continuousOn)
        (fun u hu => hb.le.trans (hb' u hu))
    have hiV : IntervalIntegrable (fun u => W b*V u) volume 0 d :=
      (continuousOn_const.mul hcV).intervalIntegrable
    have hiVW : IntervalIntegrable (fun u => V u*W (x-u)) volume 0 d :=
      (hcV.mul hcW).intervalIntegrable
    have hi : IntervalIntegrable f volume 0 d := (hcV.mul (hcW.sub continuousOn_const)).intervalIntegrable
    have he : Q x = ∫ u in (0 : ℝ)..d, f u := by
      unfold Q Noba2018.Periodic.convolution Wbar
      rw [if_neg hx.not_ge,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hiVW hiV]
      apply intervalIntegral.integral_congr
      intro u _
      unfold f
      ring
    rw [he]
    have hWnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) d) : 0 ≤ W (x-u)-W b :=
      sub_nonneg.mpr (hWm hb.le (hb.le.trans (hb' u hu)) (hb' u hu))
    refine ⟨intervalIntegral.integral_nonneg hd.le (fun u hu => mul_nonneg (hVp u hu.1) (hWnon u hu)),?_⟩
    have H := intervalIntegral.integral_mono_on hd.le hi
      (intervalIntegrable_const (c := V d*(W x-W b))) (fun u hu =>
        mul_le_mul (hVm hu.1 hd.le hu.2)
          (sub_le_sub_right (hWm (hb.le.trans (hb' u hu)) (hb.le.trans hx.le) (sub_le_self _ hu.1)) _)
          (hWnon u hu) (hVp d hd.le))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H
  change HasDerivAt Q 0 b
  apply hasDerivAt_iff_tendsto_slope.2
  have hc : ContinuousAt W b := (hWc b hb.le).continuousAt (Ici_mem_nhds hb)
  have hL : Tendsto (fun x => V 1*|W x-W b|) (𝓝[≠] b) (𝓝 0) := by
    have h := ((hc.tendsto.sub_const (W b)).abs).const_mul (V 1)
    simpa only [sub_self,abs_zero,mul_zero] using h.mono_left
      (nhdsWithin_le_nhds (s := ({b}ᶜ : Set ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun x => ?_) ?_ hL
  · rw [slope_def_field,hlo b le_rfl,sub_zero]
    by_cases h : x ≤ b
    · simp [hlo x h]
    · have hp : b < x := lt_of_not_ge h
      exact div_nonneg (hhi x hp).1 (sub_nonneg.mpr hp.le)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show b < b+1 by linarith))] with x hx
    rw [slope_def_field,hlo b le_rfl,sub_zero]
    by_cases h : x ≤ b
    · simp only [hlo x h,zero_div]
      exact mul_nonneg (hVp 1 zero_le_one) (abs_nonneg _)
    · have hp : b < x := lt_of_not_ge h
      have hh : Q x/(x-b) ≤ V (x-b)*(W x-W b) := (div_le_iff₀ (sub_pos.mpr hp)).2
        ((hhi x hp).2.trans_eq (mul_comm _ _))
      have hd : x-b ≤ 1 := by have H : x < b+1 := hx; linarith
      have hn : 0 ≤ W x-W b := sub_nonneg.mpr (hWm hb.le (hb.le.trans hp.le) hp.le)
      rw [abs_of_nonneg hn]
      exact hh.trans (mul_le_mul_of_nonneg_right (hVm (mem_Ici.mpr (sub_nonneg.mpr hp.le)) (mem_Ici.mpr zero_le_one) hd) hn)

open Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r C b : ℝ) (hb : 0 < b)
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hWm : MonotoneOn W (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (hVp : ∀ s ≥ 0, 0 ≤ V s) (hV0 : ∀ s < 0, V s = 0)
    (hWd : DifferentiableAt ℝ W b) :
    HasDerivAt (fun x => r*(W x+r*Noba2018.Periodic.convolution W V b x-r*W b*Wbar V (x-b))/C-
      r*Wdouble V (x-b)) (r*deriv W b/C) b := by
  let Q (x : ℝ) := Noba2018.Periodic.convolution W V b x-W b*Wbar V (x-b)
  let F (x : ℝ) := r*(W x+r*Noba2018.Periodic.convolution W V b x-r*W b*Wbar V (x-b))/C-r*Wdouble V (x-b)
  have hQ : HasDerivAt Q 0 b := barrierCorrectionSlope W V b hb hWc hVc hWm hVm hVp hV0
  have hP := Bridges.scalePrimitiveDerivatives V hV0 hVp hVc hVm
  have hBB : HasDerivAt (fun x => Wdouble V (x-b)) 0 b := by
    have hΔ : HasDerivAt (fun x : ℝ => x-b) 1 b := (hasDerivAt_id b).sub_const b
    have h := (hP.2.2 (b-b)).comp (h := fun x : ℝ => x-b) b hΔ
    simpa only [Function.comp_def,id_eq,sub_self,mul_one,Wbar,intervalIntegral.integral_same] using h
  have H := (((hWd.hasDerivAt.add (hQ.const_mul r)).const_mul r).div_const C).sub (hBB.const_mul r)
  have HH : HasDerivAt (fun x => r*(W x+r*Q x)/C-r*Wdouble V (x-b)) (r*deriv W b/C) b := by
    simpa only [Pi.add_def,Pi.sub_def,mul_zero,add_zero,sub_zero] using H
  apply HH.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  change F x = _
  dsimp only [F,Q]
  ring

#print axioms solution
