-- Prove2me | solution 1 for Mata2024.Bridges.coreShapeDensityFromReflectedFormulas
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:06.035826+00:00
-- url     : https://prove2.me/submissions/64a6c257-ba2f-4c10-b08f-69e03961b7c4

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_34.hex_6b.Thm_Mata2024_Bridges_densityFromContinuousDerivativeOnConvex
import Theorems.hex_82.hex_e2.Thm_Mata2024_Bridges_densityReverseClosedBand
import Theorems.hex_d7.hex_72.Thm_Mata2024_Bridges_reflectedScaleKernelDensity
import Mathlib
open MeasureTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem solution (q b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (W f : ℝ→ℝ) (hW : Continuous W) (hWm : Monotone W) (hW₀ : ∀ t≤0,W t=0)
    (hWd : ContDiffOn ℝ 1 W (Ioi 0)) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (dual : Bool) :
    let G (x : ℝ) :=
      if dual then k*Zscale q W (b-x)-∫ y in Ioo 0 b,f (b-y)*W ((b-x)-y)
      else k*W x-∫ y in Ioo 0 b,f y*W (x-y)
    ∃ d : ℝ→ℝ, DensityOn G d (Ioc 0 b) ∧ ContinuousOn d (Ioc 0 b) ∧
      ContinuousWithinAt G (Iio b) b := by
  let G (x : ℝ) :=
    if dual then k*Zscale q W (b-x)-∫ y in Ioo 0 b,f (b-y)*W ((b-x)-y)
    else k*W x-∫ y in Ioo 0 b,f y*W (x-y)
  have H (t : ℝ) (ht : 0<t) : DifferentiableAt ℝ W t :=
    (hWd.differentiableOn_one t ht).differentiableAt (Ioi_mem_nhds ht)
  have hS : Ioc (0:ℝ) b ⊆ Ioi 0 := fun _ h => h.1
  cases dual
  · have hcont : ContinuousOn (deriv W) (Ioi (0:ℝ)) := by
      have h1 : ContDiffOn ℝ ((0:ℕ∞ω)+1) W (Ioi 0) := hWd
      have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp h1
      exact contDiffOn_zero.mp h.2.2
    have dW := Mata2024.Bridges.densityFromContinuousDerivativeOnConvex W (deriv W) (Ioc 0 b)
      (convex_Ioc _ _) hW.continuousOn (measurable_deriv W) (hcont.mono hS)
      (fun x hx => (H x hx.1).hasDerivAt)
    obtain ⟨d,hD,hd,hC⟩ := Mata2024.Bridges.reflectedScaleKernelDensity b C k hb hC W W (deriv W) f
      hWm hW hW₀ H hf (fun x _ => hB x) (Ioc 0 b) Ioc_subset_Icc_self dW hW.continuousOn (hcont.mono hS)
    have hG : ContinuousWithinAt G (Iio b) b := by
      have hL : 𝓝[<] b ≤ 𝓝[Ioc (0:ℝ) b] b := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with y hy hy'
        exact ⟨hy',hy.le⟩))
      exact (hC b ⟨hb,le_rfl⟩).mono_left hL
    exact ⟨d,hD,hd,hG⟩
  · let Z := Zscale q W
    let dZ (x : ℝ) := q*W x
    have hz (x : ℝ) : HasDerivAt Z (dZ x) x := by
      have H := intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable (0:ℝ) x)
        hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
      exact (H.const_mul q).const_add 1
    have hzC : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hz x).continuousAt
    have hdC : Continuous dZ := hW.const_mul q
    have D := Mata2024.Bridges.densityFromContinuousDerivativeOnConvex Z dZ (Icc 0 b)
      (convex_Icc _ _) hzC.continuousOn hdC.measurable hdC.continuousOn (fun x _ => hz x)
    let F (y : ℝ) := f (b-y)
    obtain ⟨d,hD,hd,hCc⟩ := Mata2024.Bridges.reflectedScaleKernelDensity b C k hb hC W Z dZ F
      hWm hW hW₀ H (hf.comp (measurable_const.sub measurable_id)) (fun y _ => hB (b-y))
      (Icc 0 b) (subset_refl _) D hzC.continuousOn hdC.continuousOn
    let g (x : ℝ) := k*Z x-∫ y in Ioo 0 b,F y*W (x-y)
    have K := Mata2024.Bridges.densityReverseClosedBand b g d hD hd
    have hG : ContinuousWithinAt G (Iio b) b := by
      have hAt : ContinuousWithinAt (fun x : ℝ => b-x) (Ioc 0 b) b :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have HC : ContinuousOn G (Ioc 0 b) := hCc.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1.le⟩)
      have hL : 𝓝[<] b ≤ 𝓝[Ioc (0:ℝ) b] b := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with y hy hy'
        exact ⟨hy',hy.le⟩))
      exact (HC b ⟨hb,le_rfl⟩).mono_left hL
    exact ⟨fun x => -d (b-x),K.1,K.2,hG⟩
