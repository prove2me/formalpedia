-- Prove2me | solution 1 for Mata2024.Bridges.scaleConvolutionContinuousPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:19.762883+00:00
-- url     : https://prove2.me/submissions/67bc4910-ca30-4210-8a99-e133b7b075d8

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_0a.hex_5d.Thm_Mata2024_Bridges_boundedMeasurableConvolutionContinuous
import Theorems.hex_73.hex_df.Thm_Noba2021_Bridges_scaleKernelPrimitive
import Theorems.hex_72.hex_ac.Thm_Noba2021_Bridges_integrateShiftedKernel
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b C : ℝ) (hb : 0<b) (hC : 0≤C) (W f : ℝ→ℝ)
    (hmon : Monotone W) (hW : Continuous W) (hZ : ∀ t≤0,W t=0)
    (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hm : Measurable f) (hf : ∀ t∈Ioo 0 b, ‖f t‖≤C) :
    let G (x : ℝ) := ∫ y in Ioo 0 b, f y*W (x-y)
    ∃ d : ℝ→ℝ, Continuous d ∧ DensityOn G d (Icc 0 b) ∧ ContinuousOn G (Icc 0 b) := by
  let V := (Ioc (0:ℝ) b).indicator (deriv W)
  let F := (Ioo (0:ℝ) b).indicator f
  let G (x : ℝ) := ∫ y in Ioo 0 b,f y*W (x-y)
  let d (x : ℝ) := ∫ y : ℝ,V y*F (x-y)
  let A (x : ℝ) := ∫ t in 0..x,d t
  obtain ⟨hmV,hIV,hVP⟩ := Noba2021.Bridges.scaleKernelPrimitive W b hb hmon hW hZ hD
  have hmF : Measurable F := hm.indicator measurableSet_Ioo
  have hBF (t : ℝ) : ‖F t‖≤C := by
    by_cases h : t∈Ioo (0:ℝ) b
    · simpa only [F,indicator_of_mem h] using hf t h
    · simpa only [F,indicator_of_notMem h,norm_zero] using hC
  have hIF : Integrable F := by
    refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
    let μ := volume.restrict (Ioo (0:ℝ) b)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    refine (integrable_const C : Integrable (fun _ : ℝ => C) μ).mono' hm.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono hf
  have hd : Continuous d := Mata2024.Bridges.boundedMeasurableConvolutionContinuous V F hIV hIF C hC hBF
  have hAd (x : ℝ) : HasDerivAt A (d x) x :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have hEq (x : ℝ) (hx : x∈Ioo 0 b) : G x=A x := by
    have H := Noba2021.Bridges.integrateShiftedKernel V F hmV hIV hmF C hBF x hx.1.le
    change (∫ y : ℝ,F y*(∫ t in 0..x,V (t-y)))=A x at H
    rw [← H]
    change (∫ y in Ioo (0:ℝ) b,f y*W (x-y)) = _
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases h : y∈Ioo (0:ℝ) b
    · simp only [F,indicator_of_mem h,hVP x hx y h]
      rfl
    · simp only [F,indicator_of_notMem h,zero_mul]
  have hG : ContinuousOn G (Icc 0 b) := by
    have H : ContinuousOn (fun x => ∫ y : ℝ,F y*W (x-y)) (Icc 0 b) := by
      have hCl : Continuous (fun t => W (max (-b) (min b t))) :=
        hW.comp (continuous_const.max (continuous_const.min continuous_id))
      have hR : BddAbove (range fun t => ‖W (max (-b) (min b t))‖) := by
        have hK := ((isCompact_Icc : IsCompact (Icc (-b) b)).image hW).isBounded.subset_ball (0:ℝ)
        obtain ⟨L,hL⟩ := hK
        refine ⟨L,?_⟩
        rintro _ ⟨t,rfl⟩
        have hm : max (-b) (min b t)∈Icc (-b) b :=
          ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
        have H := hL (show W (max (-b) (min b t))∈W '' Icc (-b) b from ⟨_,hm,rfl⟩)
        rw [Metric.mem_ball,Real.dist_eq,sub_zero] at H
        exact (by simpa only [Real.norm_eq_abs] using H : ‖W (max (-b) (min b t))‖<L).le
      have hCv := hR.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hIF hCl
      refine hCv.continuousOn.congr ?_
      intro x hx
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change F y*W (x-y)=F y*W (max (-b) (min b (x-y)))
      by_cases hy : y∈Ioo (0:ℝ) b
      · rw [min_eq_right (by linarith [hx.2,hy.1]),max_eq_right (by linarith [hx.1,hy.2])]
      · simp only [F,indicator_of_notMem hy,zero_mul]
    refine H.congr ?_
    intro x _
    change G x=∫ y : ℝ,F y*W (x-y)
    rw [show (fun y => F y*W (x-y))=(Ioo (0:ℝ) b).indicator (fun y => f y*W (x-y)) by
      funext y
      by_cases h : y∈Ioo (0:ℝ) b <;> simp [F,h],integral_indicator measurableSet_Ioo]
  have hAll (x : ℝ) (hx : x∈Icc 0 b) : G x=A x := by
    rcases hx.1.eq_or_lt with h0|hp
    · have h0' : x=0 := h0.symm
      rw [h0']
      change (∫ y in Ioo (0:ℝ) b,f y*W (0-y))=∫ t in (0:ℝ)..0,d t
      rw [intervalIntegral.integral_same]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [hZ _ (sub_nonpos.mpr hy.1.le),mul_zero]
      rfl
    rcases hx.2.eq_or_lt with he|hl
    · subst x
      have hCl : b∈closure (Ioo (0:ℝ) b) := by rw [closure_Ioo hb.ne]; exact ⟨hb.le,le_rfl⟩
      haveI : (𝓝[Ioo (0:ℝ) b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
      have hF : G =ᶠ[𝓝[Ioo (0:ℝ) b] b] A := eventually_mem_nhdsWithin.mono hEq
      have hGt := (hG b ⟨hb.le,le_rfl⟩).mono (show Ioo (0:ℝ) b ⊆ Icc 0 b from fun y hy => ⟨hy.1.le,hy.2.le⟩)
      exact tendsto_nhds_unique hGt ((hAd b).continuousAt.continuousWithinAt.tendsto.congr' hF.symm)
    · exact hEq x ⟨hp,hl⟩
  refine ⟨d,hd,⟨hd.measurable,?_,?_⟩,hG⟩
  · intro x hx
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp
      (hd.continuousAt.eventually (Metric.ball_mem_nhds (d x) one_pos))
    refine ⟨ε,|d x|+1,hε,fun y hy => ?_⟩
    have H : d y∈Metric.ball (d x) 1 := hB (show y∈Metric.ball x ε by
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩)
    rw [Metric.mem_ball,Real.dist_eq] at H
    linarith [abs_sub_abs_le_abs_sub (d y) (d x)]
  · intro x hx y hy hxy
    refine ⟨hd.intervalIntegrable _ _,?_⟩
    change G y-G x=∫ u in x..y,d u
    rw [hAll x hx,hAll y hy]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun z hz => (hAd z).continuousAt.continuousWithinAt)
      (fun z _ => hAd z) (hd.intervalIntegrable _ _)).symm
