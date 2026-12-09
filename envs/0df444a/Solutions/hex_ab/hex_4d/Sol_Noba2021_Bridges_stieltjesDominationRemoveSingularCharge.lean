-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesDominationRemoveSingularCharge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:30:02.62135+00:00
-- url     : https://prove2.me/submissions/0c083532-d3f7-45b9-8b4b-2a939924ce4b

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {α : Type} [MeasurableSpace α] (R L D : Measure α)
    (h : R≤D+L) (hS : R ⟂ₘ L) : R≤D := by
  obtain ⟨S,hS,hRS,hLS⟩ := hS
  refine Measure.le_iff.mpr (fun A hA => ?_)
  have hSplit : R A=R (A ∩ Sᶜ) := by
    have H := measure_union (μ:=R) (disjoint_sdiff_inter.symm : Disjoint (A∩S) (A\S)) (hA.diff hS)
    rw [inter_union_sdiff A S,show R (A∩S)=0 from measure_mono_null inter_subset_right hRS,zero_add] at H
    simpa [diff_eq] using H
  have hB := h (A∩Sᶜ)
  rw [Measure.add_apply,show L (A∩Sᶜ)=0 from measure_mono_null inter_subset_right hLS,add_zero] at hB
  exact hSplit.trans_le (hB.trans (measure_mono inter_subset_left))
