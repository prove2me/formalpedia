-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeTailHazardLocalContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:41:25.780376+00:00
-- url     : https://prove2.me/submissions/eb3e88a9-ebc4-4ea6-aff0-27f16f8f09ee

import Mathlib
import Theorems.hex_88.hex_7e.Thm_RefractedLevy2010_Bridges_negativeHazardKernelMajorant

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (W A : ℝ → ℝ) (r : ℝ) (hr : 0<r)
    (hmW : Measurable W) (hmA : Measurable A)
    (hnW : ∀ x,0≤W x) (hnA : ∀ y,0≤A y) (hW0 : ∀ x<0,W x=0)
    (hMon : Monotone W) (hc : ContinuousOn W (Ioi 0))
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hA : IntegrableOn (fun y => (Real.exp (-r*y)-Real.exp (-(r+1)*y))*A y) (Ioi 0)) :
    let F (x y : ℝ) := (Real.exp (-r*y)*W x-W (x-y))*A y
    (∀ x>0,IntegrableOn (F x) (Ioi 0)) ∧
      ContinuousOn (fun x => ∫ y in Ioi (0:ℝ),F x y) (Ioi 0) := by
  intro F
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let E (y : ℝ) := Real.exp (-r*y)-Real.exp (-(r+1)*y)
  have hF (x : ℝ) : Measurable (F x) := by
    dsimp only [F]
    exact ((((measurable_id.const_mul (-r)).exp.mul_const (W x)).sub
      (hmW.comp (measurable_const.sub measurable_id))).mul hmA)
  have hMajorant (a b : ℝ) (ha : 0<a) (hb : a≤b) :
      ∃ C : ℝ,0≤C ∧ ∀ x∈Icc a b,∀ᵐ y ∂μ,‖F x y‖≤C*(E y*A y) := by
    obtain ⟨K,hK⟩ := hLip (a/2) b (by linarith) (by linarith)
    obtain ⟨C,hCn,hC⟩ :=
      RefractedLevy2010.Bridges.negativeHazardKernelMajorant W hnW hMon hW0 a b r ha hb hr K hK
    refine ⟨C,hCn,fun x hx => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    rw [Real.norm_eq_abs,show F x y=(Real.exp (-r*y)*W x-W (x-y))*A y from rfl,abs_mul,
      abs_of_nonneg (hnA y)]
    exact (mul_le_mul_of_nonneg_right (hC x hx y hy) (hnA y)).trans_eq (mul_assoc _ _ _)
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨C,_,hC⟩ := hMajorant x x hx le_rfl
    exact (hA.const_mul C).mono' (hF x).aestronglyMeasurable (hC x ⟨le_rfl,le_rfl⟩)
  · intro x hx
    let a := x/2
    let b := x+1
    have ha : 0<a := by dsimp [a]; linarith [mem_Ioi.mp hx]
    have hx' : x∈Ioo a b := by dsimp [a,b]; exact ⟨by linarith [mem_Ioi.mp hx],by linarith⟩
    have hN : ∀ᶠ z in 𝓝 x, z∈Icc a b := mem_of_superset (Ioo_mem_nhds hx'.1 hx'.2) Ioo_subset_Icc_self
    apply ContinuousAt.continuousWithinAt
    change Tendsto (fun z => ∫ y,F z y ∂μ) (𝓝 x) (𝓝 (∫ y,F x y ∂μ))
    obtain ⟨C,_,hC⟩ := hMajorant a b ha ((Ioo_subset_Icc_self hx').1.trans (Ioo_subset_Icc_self hx').2)
    apply tendsto_integral_filter_of_dominated_convergence (fun y => C*(E y*A y))
    · exact .of_forall fun z => (hF z).aestronglyMeasurable
    · exact hN.mono fun z hz => hC z hz
    · exact hA.const_mul C
    · have hNo : ∀ᵐ y ∂μ,y≠x := ae_restrict_of_ae (μ := (volume : Measure ℝ)) (ae_iff.mpr (by simp))
      filter_upwards [hNo] with y hy
      have hWx : ContinuousAt W x := hc.continuousAt (Ioi_mem_nhds hx)
      have hWy : ContinuousAt W (x-y) := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hy.symm) with h|h
        · have hEv : ∀ᶠ z in 𝓝 (x-y),z∈Iio (0:ℝ) := Iio_mem_nhds h
          exact (show ContinuousAt (fun _ : ℝ => (0:ℝ)) (x-y) from continuousAt_const).congr
            (hEv.mono fun z hz => (hW0 z hz).symm)
        · exact hc.continuousAt (Ioi_mem_nhds h)
      have hShift : ContinuousAt (fun z : ℝ => z-y) x := continuous_id.continuousAt.sub continuousAt_const
      have hThen : ContinuousAt (fun z => W (z-y)) x := hWy.tendsto.comp hShift.tendsto
      have hEnd := ((hWx.const_mul (Real.exp (-r*y))).sub hThen).mul_const (A y)
      exact hEnd.tendsto
