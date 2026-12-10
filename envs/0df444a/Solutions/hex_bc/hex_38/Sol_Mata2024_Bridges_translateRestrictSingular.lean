-- Prove2me | solution 1 for Mata2024.Bridges.translateRestrictSingular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:39:45.406328+00:00
-- url     : https://prove2.me/submissions/ad8b157b-b1fb-40c4-b6d4-34bdf98557b9

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) (h : μ ⟂ₘ ν) (J : Set ℝ) (τ : ℝ) :
    ((μ.restrict J).map (fun s => τ+s)) ⟂ₘ ((ν.restrict J).map (fun s => τ+s)) := by
  obtain ⟨A,hA,hμ,hν⟩ := h
  let B : Set ℝ := (fun s : ℝ => s-τ) ⁻¹' A
  have hm : Measurable (fun s : ℝ => τ+s) := measurable_const.add measurable_id
  have hB : MeasurableSet B := hA.preimage (measurable_id.sub measurable_const)
  have he : (fun s : ℝ => τ+s) ⁻¹' B = A := by
    ext s
    change τ+s-τ ∈ A ↔ s ∈ A
    rw [add_comm,add_sub_cancel_right]
  refine ⟨B,hB,?_,?_⟩
  · rw [Measure.map_apply hm hB,he,Measure.restrict_apply hA]
    exact measure_mono_null inter_subset_left hμ
  · rw [Measure.map_apply hm hB.compl,preimage_compl,he,Measure.restrict_apply hA.compl]
    exact measure_mono_null inter_subset_left hν
