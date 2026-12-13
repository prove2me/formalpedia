-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedJumpHazardAsSpatialOperator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:10.122239+00:00
-- url     : https://prove2.me/submissions/8726dd32-beec-466c-b84e-e84008c1e951

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous
import Theorems.hex_5f.hex_71.Thm_RefractedLevy2010_Bridges_hazardKernelExchange
import Theorems.hex_57.hex_12.Thm_RefractedLevy2010_Bridges_refractedKernelHazardParts

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal
noncomputable section

theorem solution (W V A : ℝ → ℝ) (δ b r x : ℝ) (hb : 0<b) (hbx : b≤x)
    (hAn : ∀ y,0≤A y)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z)))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ),f z y*A y
    let c (y : ℝ) := if b≤y then Real.exp (-r*y)/δ
      else tailLaplace (fun s => deriv W (s-y)) r b
    let D := tailLaplace (deriv W) r b
    let w₀ := w W V δ b x 0
    (D≠0) →
    (∀ y>0,y≠b → Real.exp (-r*y)*D-c y =
      r*(∫ z in Ioi b,Real.exp (-r*z)*f z y)-Real.exp (-r*b)*f b y) →
    IntegrableOn (fun y => f b y*A y) (Ioi 0) →
    IntegrableOn (fun y => f x y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    Integrable (fun p : ℝ × ℝ => deriv V (x-p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioc b x)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn (fun y=>downDensity W V δ b r x y*A y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y)
      = H x+δ*(V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z)) -
        w₀/D*(r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b) := by
  intro f H c D w₀ hD hTail hx₁ hx₂ hWgt hComp
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let C (y : ℝ) := A y*(∫ z in Ioc b x,deriv V (x-z)*f z y)
  let T (y : ℝ) := A y*(∫ z in Ioi b,Real.exp (-r*z)*f z y)
  obtain ⟨_,hTi,hTv⟩ := Bridges.hazardKernelExchange f (fun z => Real.exp (-r*z)) A
    (volume.restrict (Ioi b)) ν hWgt
  obtain ⟨_,hCi,hCv⟩ := Bridges.hazardKernelExchange f (fun z => deriv V (x-z)) A
    (volume.restrict (Ioc b x)) ν hComp
  have hw : w₀=W x+δ*(V 0*W x-V (x-b)*W b+(∫ z in b..x,deriv V (x-z)*W z)) := by
    have E := Bridges.refractedKernelHazardParts W V δ b x 0 hbx (ne_of_lt hb)
      (ne_of_lt (hb.trans_le hbx)) hW0 hV0 hWc hVc hConv
    simpa only [kernel,if_neg (not_le.mpr hb),w₀,sub_zero] using E
  let F (z y : ℝ) := f z y*A y
  let J (y : ℝ) := F x y+δ*(V 0*F x y-V (x-b)*F b y+C y) -
    w₀/D*(r*T y-Real.exp (-r*b)*F b y)
  have hJi : Integrable J ν := by
    exact (hx₂.add (((hx₂.const_mul (V 0)).sub (hx₁.const_mul (V (x-b)))).add hCi |>.const_mul δ)).sub
      (((hTi.const_mul r).sub (hx₁.const_mul (Real.exp (-r*b)))).const_mul (w₀/D))
  have head (y : ℝ) (hy : 0<y) (hbn : y≠b) (hxn : y≠x)
      (hiF : IntervalIntegrable (fun z=>deriv V (x-z)*f z y) volume b x) :
      Real.exp (-r*y)*w₀-kernel W V δ b x y =
        f x y+δ*(V 0*f x y-V (x-b)*f b y+(∫ z in b..x,deriv V (x-z)*f z y)) := by
    rw [hw,Bridges.refractedKernelHazardParts W V δ b x y hbx hbn hxn hW0 hV0 hWc hVc hConv]
    have ac : ContinuousOn W (uIcc (0:ℝ) x) :=
      (hWc 0 x le_rfl (hb.le.trans hbx)).continuousOn
    have hi₀ : IntervalIntegrable (fun z=>deriv V (x-z)*W z) volume b x := by
      have hv := Bridges.reflectedAbsolutelyContinuous V b x x hbx
        (hVc _ _ (by simp) (by simp [sub_nonneg.mpr hbx]))
      have hh : IntervalIntegrable (fun z => -(deriv V (x-z)*W z)) volume b x := by
        simpa only [deriv_comp_const_sub,neg_mul] using
          hv.intervalIntegrable_deriv.mul_continuousOn
            (ac.mono (by rw [uIcc_of_le hbx,uIcc_of_le (hb.le.trans hbx)]; exact Icc_subset_Icc_left hb.le))
      convert hh.neg using 1
      funext z
      simp
    have hi₁ : IntervalIntegrable (fun z=>deriv V (x-z)*W (z-y)) volume b x := by
      convert (hi₀.const_mul (Real.exp (-r*y))).sub hiF using 1
      funext z
      dsimp only [Pi.sub_apply,f]
      ring
    simp_rw [f,mul_sub,show ∀ z,deriv V (x-z)*(Real.exp (-r*y)*W z) =
      Real.exp (-r*y)*(deriv V (x-z)*W z) by intro; ring]
    rw [intervalIntegral.integral_sub (hi₀.const_mul _) hi₁,intervalIntegral.integral_const_mul]
    ring
  have hJ : (fun y=>downDensity W V δ b r x y*A y) =ᵐ[ν] J := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ)),ν.ae_ne b,ν.ae_ne x,
      hComp.prod_left_ae] with y hy hbn hxn hI
    by_cases hAy : A y=0
    · simp [J,F,C,T,hAy]
    have hiF : IntervalIntegrable (fun z=>deriv V (x-z)*f z y) volume b x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbx]
      have hh := hI.div_const (A y)
      refine hh.congr (Eventually.of_forall fun z=> ?_)
      change deriv V (x-z)*f z y*A y/A y=_
      exact mul_div_cancel_right₀ _ hAy
    have E := hTail y hy hbn
    have G := head y hy hbn hxn hiF
    have hh : w₀/D*c y-kernel W V δ b x y =
        (Real.exp (-r*y)*w₀-kernel W V δ b x y)-w₀/D*(Real.exp (-r*y)*D-c y) := by
      field_simp; ring
    simp only [downDensity,if_pos (mem_Ioi.mp hy).le]
    change (w₀/D*c y-kernel W V δ b x y)*A y=J y
    rw [hh,E,G,intervalIntegral.integral_of_le hbx]
    dsimp only [J,F,C,T]
    ring
  refine ⟨hJi.congr hJ.symm,?_⟩
  change (∫ y,downDensity W V δ b r x y*A y ∂ν)=_
  rw [integral_congr_ae hJ]
  dsimp only [J,F]
  have h1 := integral_sub (hx₂.add (((hx₂.const_mul (V 0)).sub (hx₁.const_mul (V (x-b)))).add hCi |>.const_mul δ))
      (((hTi.const_mul r).sub (hx₁.const_mul (Real.exp (-r*b)))).const_mul (w₀/D))
  simp only [Pi.add_apply,Pi.sub_apply] at h1
  have h2 := integral_add hx₂ (((hx₂.const_mul (V 0)).sub (hx₁.const_mul (V (x-b)))).add hCi |>.const_mul δ)
  simp only [Pi.add_apply,Pi.sub_apply] at h2
  have h3 := integral_add ((hx₂.const_mul (V 0)).sub (hx₁.const_mul (V (x-b)))) hCi
  simp only [Pi.add_apply,Pi.sub_apply] at h3
  rw [h1,h2,integral_const_mul,h3,
    integral_sub (hx₂.const_mul (V 0)) (hx₁.const_mul (V (x-b))),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub (hTi.const_mul r) (hx₁.const_mul (Real.exp (-r*b))),integral_const_mul,integral_const_mul,
    hCv,hTv,intervalIntegral.integral_of_le hbx]
