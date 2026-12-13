-- Prove2me | solution 1 for KLP2012.Bridges.thresholdShiftedBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:24:43.368174+00:00
-- url     : https://prove2.me/submissions/331c1045-3e68-40fc-a4a0-e4c0f8204cf4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (G : ℝ → ℝ) (r a : ℝ) (hr : 0<r) (ha : 0≤a)
    (hG : StrictMonoOn G (Ici a)) (hInf : Tendsto G atTop atTop)
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*G u) (Ioi 0)) :
    let H (b : ℝ) := r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*G y
    (∀ x≥a, G x < H x) ∧ Tendsto H atTop atTop := by
  intro H
  let E (u : ℝ) := Real.exp (-r*u)
  let F (b u : ℝ) := E u*G (b+u)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have iE : Integrable E μ := integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0
  have hE : (∫ u,E u ∂μ)=r⁻¹ := by
    change (∫ u in Ioi (0:ℝ),Real.exp (-r*u))=_
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hr) 0]
    simp
  have hTrans (b : ℝ) (hb : 0≤b) : Integrable (F b) μ ∧ H b=r*(∫ u,F b u ∂μ) := by
    have i : IntegrableOn (fun u=>Real.exp (-r*u)*G u) (Ioi (b+0)) :=
      hI.mono_set (Ioi_subset_Ioi (by simpa using hb))
    obtain ⟨hi,hh⟩ := RefractedLevy2010.Bridges.translateTailLaplace G r b 0 i
    refine ⟨hi,?_⟩
    simp only [RefractedLevy2010.tailLaplace,add_zero] at hh
    dsimp only [H,F,E,μ]
    rw [hh]
    ring
  have hBase (c : ℝ) : r*(∫ u,c*E u ∂μ)=c := by
    rw [integral_const_mul,hE]
    field_simp
  constructor
  · intro x hx
    obtain ⟨ix,hxH⟩ := hTrans x (ha.trans hx)
    have hP (u : ℝ) (hu : 0<u) : G x*E u<F x u := by
      have H' : G x<G (x+u) := hG (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)
      dsimp only [F]
      rw [mul_comm (G x)]
      exact mul_lt_mul_of_pos_left H' (Real.exp_pos _)
    have hμ : 0<μ (Ioi (0:ℝ)) := by simp [μ,Measure.restrict_apply]
    have hInt : 0<∫ u,F x u-G x*E u ∂μ := by
      have hn : 0≤ᵐ[μ] fun u=>F x u-G x*E u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with u hu
        exact (sub_pos.mpr (hP u hu)).le
      apply (integral_pos_iff_support_of_nonneg_ae hn (ix.sub (iE.const_mul (G x)))).2
      exact hμ.trans_le (measure_mono fun u hu=>(sub_pos.mpr (hP u hu)).ne')
    rw [integral_sub ix (iE.const_mul _)] at hInt
    rw [hxH,← hBase (G x)]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hInt) hr
  · apply tendsto_atTop.2
    intro C
    obtain ⟨A,hA⟩ := eventually_atTop.mp (hInf.eventually_ge_atTop C)
    filter_upwards [eventually_ge_atTop (max 0 A)] with x hx
    have hx0 := (le_max_left 0 A).trans hx
    have hxA := (le_max_right 0 A).trans hx
    obtain ⟨ix,hxH⟩ := hTrans x hx0
    have hJ : (∫ u,C*E u ∂μ)≤∫ u,F x u ∂μ := by
      apply integral_mono_ae (iE.const_mul C) ix
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with u hu
      have h : C≤G (x+u) := hA _ (by linarith [mem_Ioi.mp hu])
      dsimp only [F]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    rw [hxH,← hBase C]
    exact mul_le_mul_of_nonneg_left hJ hr.le
