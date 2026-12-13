-- Prove2me | solution 1 for RefractedLevy2010.Bridges.correctedScaleDerivativeAC
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:07:54.055344+00:00
-- url     : https://prove2.me/submissions/1bfd0fa6-e51f-438b-889e-c6bad4768736

import Mathlib
import Theorems.hex_92.hex_80.Thm_RefractedLevy2010_Bridges_weightedACTailParts
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (g r : ℝ)
    (hC : ContDiffOn ℝ 1 (deriv W) (Ioi 0))
    (hc : ContinuousOn (fun z : ℝ=>if z=0 then g else deriv W z) (Ici 0))
    (hI : IntegrableOn (fun z=>Real.exp (-r*z)*deriv W z) (Ioi 0))
    (hJ : IntegrableOn (fun z=>Real.exp (-r*z)*deriv (deriv W) z) (Ioi 0)) :
    (∀ t≥0, AbsolutelyContinuousOnInterval (fun z : ℝ=>if z=0 then g else deriv W z) 0 t) ∧
    (∫ z in Ioi (0:ℝ),Real.exp (-r*z)*deriv (deriv W) z) =
      r*(∫ z in Ioi (0:ℝ),Real.exp (-r*z)*deriv W z)-g := by
  let D (z : ℝ) := if z=0 then g else deriv W z
  let E := deriv (deriv W)
  have hE (t : ℝ) (ht : 0≤t) : IntervalIntegrable E volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    let C := Real.exp (|r| *t)
    apply ((hJ.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) t ⊆ Ioi 0)).abs.const_mul C).mono'
      (measurable_deriv (deriv W)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
    have hz0 : 0≤z := hz.1.le
    have hB : r*z≤|r| *t := (mul_le_mul_of_nonneg_right (le_abs_self r) hz0).trans
      (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg r))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      |E z| = Real.exp (r*z)*(Real.exp (-r*z)*|E z|) := by
        rw [← mul_assoc,← Real.exp_add,show r*z + -r*z=0 by ring,Real.exp_zero,one_mul]
      _ ≤ C*(Real.exp (-r*z)*|E z|) := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) (by positivity)
  have hd (z : ℝ) (hz : 0<z) : HasDerivAt D (E z) z := by
    have hd' := ((hC.differentiableOn (by decide) z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact if_neg (mem_Ioi.mp hy).ne'
  have H (t : ℝ) (ht : 0≤t) : AbsolutelyContinuousOnInterval D 0 t := by
    have Hprim (x : ℝ) (hx : x∈uIcc 0 t) : D x=(∫ z in (0:ℝ)..x,E z)+g := by
      rw [uIcc_of_le ht] at hx
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hc.mono fun z hz=>hz.1) (fun z hz=>hd z hz.1) (hE x hx.1)
      change (∫ z in (0:ℝ)..x,E z)=D x-D 0 at he
      rw [he,show D 0=g by simp [D],sub_add_cancel]
    have hh := (hE t ht).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    rw [absolutelyContinuousOnInterval_iff] at hh ⊢
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := hh ε hε
    refine ⟨δ,hδ,fun S hS hs=>?_⟩
    convert hb S hS hs using 2
    rename_i i hi
    rw [Hprim _ (hS.1 i hi).1,Hprim _ (hS.1 i hi).2,dist_add_right]
  have hEq : D =ᵐ[volume.restrict (Ioi 0)] deriv W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
    exact if_neg (mem_Ioi.mp hz).ne'
  have hDe : deriv D =ᵐ[volume.restrict (Ioi 0)] E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
    exact (hd z hz).deriv
  have hEq' : (fun z=>Real.exp (-r*z)*D z) =ᵐ[volume.restrict (Ioi 0)] fun z=>Real.exp (-r*z)*deriv W z := hEq.mono fun z hz=>congrArg (fun v=>Real.exp (-r*z)*v) hz
  have hDe' : (fun z=>Real.exp (-r*z)*deriv D z) =ᵐ[volume.restrict (Ioi 0)] fun z=>Real.exp (-r*z)*E z := hDe.mono fun z hz=>congrArg (fun v=>Real.exp (-r*z)*v) hz
  refine ⟨H,?_⟩
  have hP := RefractedLevy2010.Bridges.weightedACTailParts D r 0 H
    (hI.congr hEq'.symm) (hJ.congr hDe'.symm)
  rw [integral_congr_ae hEq',integral_congr_ae hDe'] at hP
  simpa [D] using hP
