-- Prove2me | solution 1 for Noba2018.Periodic.zeroBarrierProfileApprox
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:27:09.505699+00:00
-- url     : https://prove2.me/submissions/d0cdf3f4-1639-4766-8227-77c463fbffe4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- At the zero barrier, the convolution correction is bounded by the
continuous scale increment times the current scale value. This comparison
uses values, not any finite first moment of the mixture at the origin. -/
private theorem zeroBarrierSecantBound (W V : ℝ → ℝ) (r C x : ℝ) (hr : 0 < r) (hC : 0 < C) (hx : 0 < x)
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hWm : MonotoneOn W (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (hVp : ∀ s ≥ 0, 0 ≤ V s) :
    let F (z : ℝ) := r*(W z+r*Noba2018.Periodic.convolution W V 0 z-r*W 0*Wbar V z)/C-r*Wdouble V z
    (F x-F 0)/x ≤ r/C*((W x-W 0)/x) + (r^2/C)*(V x*(W x-W 0)) := by
  dsimp only
  let G (u : ℝ) := V u*(W (x-u)-W 0)
  let M := V x*(W x-W 0)
  have hcV : ContinuousOn V (Icc 0 x) := hVc.mono Icc_subset_Ici_self
  have hcW : ContinuousOn (fun u : ℝ => W (x-u)) (Icc 0 x) :=
    hWc.comp ((continuous_const.sub continuous_id).continuousOn)
      (fun u hu => mem_Ici.mpr (sub_nonneg.mpr hu.2))
  have hel : (∫ u in (0 : ℝ)..x,G u) ≤ x*M := by
    have hcG : ContinuousOn G (Icc 0 x) := hcV.mul (hcW.sub continuousOn_const)
    have hIG : IntervalIntegrable G volume 0 x := by
      exact (by rwa [uIcc_of_le hx.le] : ContinuousOn G (uIcc (0 : ℝ) x)).intervalIntegrable
    have H := intervalIntegral.integral_mono_on hx.le hIG (intervalIntegrable_const (c := M))
      (fun u hu => by
        have hxu : 0 ≤ x-u := sub_nonneg.mpr hu.2
        have hWnon : 0 ≤ W (x-u)-W 0 := sub_nonneg.mpr (hWm (mem_Ici.mpr le_rfl) hxu hxu)
        have hWle : W (x-u) ≤ W x := hWm hxu hx.le (sub_le_self _ hu.1)
        exact mul_le_mul (hVm hu.1 hx.le hu.2) (sub_le_sub_right hWle _)
          hWnon (hVp x hx.le))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H
  have hConv : Noba2018.Periodic.convolution W V 0 x-W 0*Wbar V x = ∫ u in (0 : ℝ)..x,G u := by
    unfold Noba2018.Periodic.convolution Wbar
    rw [if_neg hx.not_ge,sub_zero,← intervalIntegral.integral_const_mul]
    have hI₀ : IntervalIntegrable (fun u => V u*W (x-u)) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.le] 
      exact hcV.mul hcW
    have hI₁ : IntervalIntegrable (fun u => W 0*V u) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.le]
      exact continuousOn_const.mul hcV
    rw [← intervalIntegral.integral_sub hI₀ hI₁]
    apply intervalIntegral.integral_congr
    intro u _
    unfold G
    ring
  have hB (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Wbar V y :=
    intervalIntegral.integral_nonneg hy (fun u hu => hVp u hu.1)
  have hBB : 0 ≤ Wdouble V x :=
    intervalIntegral.integral_nonneg hx.le (fun u hu => hB u hu.1)
  have hF0 : r*(W 0+r*Noba2018.Periodic.convolution W V 0 0-r*W 0*Wbar V 0)/C-r*Wdouble V 0 =
      r*W 0/C := by
    simp [Noba2018.Periodic.convolution,Wbar,Wdouble]
  rw [hF0]
  have hM : (∫ u in (0 : ℝ)..x,G u)/x ≤ M := by
    apply (div_le_iff₀ hx).2
    simpa only [mul_comm M x] using hel
  rw [← hConv] at hM
  have hfac := mul_le_mul_of_nonneg_left hM (div_nonneg (sq_nonneg r) hC.le)
  have hn := mul_nonneg hr.le hBB
  have hn' := div_nonneg hn hx.le
  calc
    _ = r/C*((W x-W 0)/x) + (r^2/C)*((Noba2018.Periodic.convolution W V 0 x-W 0*Wbar V x)/x) -
      r*Wdouble V x/x := by
        simp only [Noba2018.Periodic.convolution,if_neg hx.not_ge,sub_zero,Wbar,Wdouble]
        ring
    _ ≤ _ := by
      change r/C*((W x-W 0)/x) + (r^2/C)*((Noba2018.Periodic.convolution W V 0 x-W 0*Wbar V x)/x) -
        r*Wdouble V x/x ≤ r/C*((W x-W 0)/x) + (r^2/C)*M
      exact (sub_le_self _ hn').trans (add_le_add_right hfac _)

open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- An upper bound on the right liminf of scale secants, plus a vanishing
error in profile secants, gives a nearby small derivative by the mean value
theorem. No derivative at zero or minimum of the signed mixture is assumed. -/
private theorem secantLiminfGivesNearbySlope (F W E : ℝ → ℝ) (r C x : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hx : 0 < x)
    (hFc : ContinuousOn F (Ici 0)) (hFd : ∀ s > 0, DifferentiableAt ℝ F s)
    (hErr : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0))
    (hBound : ∀ s > 0, (F s-F 0)/s ≤ (r/C)*((W s-W 0)/s)+E s)
    (hOrigin : liminf (fun s : ℝ => (((W s-W 0)/s : ℝ) : EReal)) (𝓝[>] (0:ℝ))
      ≤ ((C/r : ℝ) : EReal)) :
    ∀ ε > 0, ∃ y, 0 < y ∧ y ≤ x ∧ deriv F y ≤ 1+ε := by
  intro ε hε
  let δ := ε*C/(2*r)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh : ((C/r : ℝ) : EReal) < ((C/r+δ : ℝ) : EReal) := by
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)
  have hf : ∃ᶠ z : ℝ in 𝓝[>] (0:ℝ), (((W z-W 0)/z : ℝ) : EReal) < ((C/r+δ : ℝ) : EReal) := by
    intro hn
    have H : ∀ᶠ z in 𝓝[>] (0:ℝ), ((C/r+δ : ℝ) : EReal) ≤ (((W z-W 0)/z : ℝ) : EReal) :=
      hn.mono (fun z hz => le_of_not_gt hz)
    exact (not_le_of_gt (hOrigin.trans_lt hh)) (le_liminf_of_le (h := H))
  have hε' : 0 < ε/2 := half_pos hε
  have hN : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 x := Ioc_mem_nhdsGT hx
  have hE : ∀ᶠ s in 𝓝[>] (0 : ℝ), E s < ε/2 := hErr.eventually (Iio_mem_nhds hε')
  obtain ⟨z,hz,hzN,hzE⟩ := (hf.and_eventually (hN.and hE)).exists
  have hz0 : 0 < z := hzN.1
  have hWG : (W z-W 0)/z < C/r+δ := EReal.coe_lt_coe_iff.mp hz
  have hF0 := hBound z hz0
  have hF1 := mul_le_mul_of_nonneg_left hWG.le (div_nonneg hr.le hC.le)
  have hC2 : r/C*(C/r+δ) = 1+ε/2 := by
    dsimp [δ]
    field_simp [hr.ne',hC.ne'] <;> ring
  rw [hC2] at hF1
  obtain ⟨y,hy,hyEq⟩ := exists_deriv_eq_slope F hz0 (hFc.mono Icc_subset_Ici_self)
    (fun s hs => (hFd s hs.1).differentiableWithinAt)
  refine ⟨y,hy.1,hy.2.le.trans hzN.2,?_⟩
  rw [hyEq,sub_zero]
  linarith

open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r C x : ℝ) (hr : 0 < r) (hC : 0 < C) (hx : 0 < x)
    (hWc : ContinuousOn W (Ici 0)) (hVc : ContinuousOn V (Ici 0))
    (hWm : MonotoneOn W (Ici 0)) (hVm : MonotoneOn V (Ici 0)) (hVp : ∀ s ≥ 0, 0 ≤ V s)
    (hOrigin : rightSlopeZero W ≤ ((C/r : ℝ) : EReal)) :
    let F (z : ℝ) := r*(W z+r*Noba2018.Periodic.convolution W V 0 z-r*W 0*Wbar V z)/C-r*Wdouble V z
    ContinuousOn F (Ici 0) → (∀ y > 0, DifferentiableAt ℝ F y) →
    ∀ ε > 0, ∃ y, 0 < y ∧ y ≤ x ∧ deriv F y ≤ 1+ε := by
  dsimp only
  intro hc hd
  let E (y : ℝ) := (r^2/C)*(V y*(W y-W 0))
  have hW0 : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
    ((hWc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have hV0 : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) :=
    ((hVc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have hE : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [E,sub_self,mul_zero] using (hV0.mul (hW0.sub_const (W 0))).const_mul (r^2/C)
  exact secantLiminfGivesNearbySlope _ W E r C x hr hC hx hc hd hE
    (fun s hs => zeroBarrierSecantBound W V r C s hr hC hs hWc hVc hWm hVm hVp) hOrigin

#print axioms solution
