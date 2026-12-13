-- Prove2me | solution 1 for RefractedLevy2010.Bridges.slidingWindowLIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:36.835044+00:00
-- url     : https://prove2.me/submissions/52106ba0-afac-4855-99de-620e1a1b73bb

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (g : ℝ → ℝ≥0∞) (hG : Measurable g)
    (b T y : ℝ) (hy : 0≤y) :
    (∫⁻ x in Ioc b T, ∫⁻ z in Ioc (x-y) x, g z) ≤
      ENNReal.ofReal y*(∫⁻ z in Ioc (b-y) T,g z) := by
  let μ := (volume : Measure ℝ).restrict (Ioc b T)
  let U := {p : ℝ × ℝ | p.1-y < p.2 ∧ p.2 ≤ p.1}.indicator (fun p=>g p.2)
  have hUm : Measurable U := (hG.comp measurable_snd).indicator
    ((measurableSet_lt (measurable_fst.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
  have hU (x : ℝ) : (∫⁻ z,U (x,z)) = ∫⁻ z in Ioc (x-y) x,g z := by
    change (∫⁻ z,(Ioc (x-y) x).indicator g z)=_
    rw [lintegral_indicator measurableSet_Ioc]
  simp_rw [← hU]
  change (∫⁻ x,(∫⁻ z,U (x,z)) ∂μ)≤_
  rw [lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ))
    (f := fun x z=>U (x,z)) hUm.aemeasurable,← lintegral_indicator measurableSet_Ioc]
  rw [← lintegral_const_mul _ (hG.indicator measurableSet_Ioc)]
  apply lintegral_mono
  intro z
  change (∫⁻ (x:ℝ),U (x,z) ∂μ) ≤ ENNReal.ofReal y*(Ioc (b-y) T).indicator g z
  have e : (fun x => U (x,z))=(Ico z (z+y)).indicator (fun _=>g z) := by
    funext x
    have he : (x,z)∈{p : ℝ × ℝ | p.1-y < p.2 ∧ p.2≤p.1} ↔ x∈Ico z (z+y) := by
      change (x-y<z ∧ z≤x) ↔ z≤x ∧ x<z+y
      constructor
      · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by linarith⟩
      · rintro ⟨h₁,h₂⟩; exact ⟨by linarith,h₁⟩
    simp only [U,indicator_apply,he]
  rw [e,lintegral_indicator measurableSet_Ico,setLIntegral_const]
  by_cases hz : z∈Ioc (b-y) T
  · rw [indicator_of_mem hz,mul_comm (g z)]
    apply mul_le_mul_left
    calc
      μ (Ico z (z+y)) ≤ volume (Ico z (z+y)) := Measure.restrict_le_self _
      _=ENNReal.ofReal y := by rw [Real.volume_Ico,add_sub_cancel_left]
  · rw [indicator_of_notMem hz,mul_zero]
    have h0 : μ (Ico z (z+y))=0 := by
      rw [Measure.restrict_apply measurableSet_Ico]
      have e₀ : Ico z (z+y) ∩ Ioc b T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x h
        exact hz ⟨by linarith [h.1.2,h.2.1],h.1.1.trans h.2.2⟩
      rw [e₀,measure_empty]
    rw [h0,mul_zero]
