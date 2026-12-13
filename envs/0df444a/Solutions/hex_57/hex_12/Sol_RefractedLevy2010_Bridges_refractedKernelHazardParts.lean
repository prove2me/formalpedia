-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedKernelHazardParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:10.069041+00:00
-- url     : https://prove2.me/submissions/89585663-ee80-4a4a-aa17-f0cd6140222b

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b x y : ℝ) (hb : b≤x) (hy : y≠b) (hxy : y≠x)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z)))) :
    kernel W V δ b x y =
      W (x-y)+δ*(V 0*W (x-y)-V (x-b)*W (b-y)+
        (∫ z in b..x,deriv V (x-z)*W (z-y))) := by
  let J (z : ℝ) := W (z-y)
  let K (z : ℝ) := V (x-z)
  have hK : AbsolutelyContinuousOnInterval K b x :=
    Bridges.reflectedAbsolutelyContinuous V b x x hb
      (hVc _ _ (by simp) (by simp [sub_nonneg.mpr hb]))
  have hKd (z : ℝ) : deriv K z = -deriv V (x-z) := by
    exact deriv_comp_const_sub V x z
  by_cases hbY : b≤y
  · have hby : b<y := lt_of_le_of_ne hbY hy.symm
    have hZW : W (b-y)=0 := hW0 _ (sub_neg.mpr hby)
    by_cases hyx : y≤x
    · have hyx' : y<x := lt_of_le_of_ne hyx hxy
      have hCut : (∫ z in b..x,deriv V (x-z)*W (z-y)) =
          ∫ z in y..x,deriv V (x-z)*W (z-y) := by
        rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hyx]
        apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
          (Ioc_subset_Ioc_left hbY)
        filter_upwards [(volume : Measure ℝ).ae_ne y] with z hn hz
        have hzy : z≤y := le_of_not_gt (fun h => hz.2 ⟨h,hz.1.2⟩)
        rw [hW0 _ (sub_neg.mpr (lt_of_le_of_ne hzy hn)),mul_zero]
      have hSub : (∫ z in y..x,deriv V (x-z)*W (z-y)) =
          ∫ z in (0:ℝ)..(x-y),deriv V z*W (x-y-z) := by
        let B (s : ℝ) := deriv V s*W (x-y-s)
        have e : (fun z => deriv V (x-z)*W (z-y))=fun z=>B (x-z) := by
          funext z; dsimp [B]; rw [show x-y-(x-z)=z-y by ring]
        rw [e,intervalIntegral.integral_comp_sub_left,sub_self]
      rw [kernel,if_pos hbY,hZW,mul_zero,sub_zero,hCut,hSub]
      exact hConv _ (sub_pos.mpr hyx')
    · have h : x<y := lt_of_not_ge hyx
      rw [kernel,if_pos hbY,hW0 _ (sub_neg.mpr h),hV0 _ (sub_neg.mpr h),hZW,mul_zero,mul_zero,sub_self]
      have hZ : (∫ z in b..x,deriv V (x-z)*W (z-y))=0 := by
        rw [intervalIntegral.integral_of_le hb]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
        change deriv V (x-z)*W (z-y)=0
        rw [hW0 _ (sub_neg.mpr (hz.2.trans_lt h)),mul_zero]
      simp [hZ]
  · have hY : y≤b := le_of_not_ge hbY
    have hJ : AbsolutelyContinuousOnInterval J b x := by
      have H₀ := hWc (b-y) (x-y) (sub_nonneg.mpr hY) (sub_le_sub_right hb y)
      have H₁ : AbsolutelyContinuousOnInterval W (0-(y-b)) (0-(y-x)) := by simpa using H₀
      have H₂ := Bridges.reflectedAbsolutelyContinuous W (y-x) (y-b) 0 (sub_le_sub_left hb y) H₁
      simpa only [zero_sub,neg_sub] using
        Bridges.reflectedAbsolutelyContinuous (fun s => W (0-s)) b x y hb H₂
    have hj (z : ℝ) : deriv J z = deriv W (z-y) := by
      change deriv (fun z => W (z-y)) z=_
      exact deriv_comp_sub_const W y z
    have hParts := hK.integral_mul_deriv_eq_deriv_mul hJ
    simp_rw [hKd,hj,neg_mul,intervalIntegral.integral_neg] at hParts
    rw [kernel,if_neg hbY,w]
    have hh : (∫ z in b..x,V (x-z)*deriv W (z-y)) =
        V 0*W (x-y)-V (x-b)*W (b-y)+(∫ z in b..x,deriv V (x-z)*W (z-y)) := by
      simpa only [K,J,sub_self,sub_neg_eq_add] using hParts
    rw [hh]
