-- Prove2me | solution 1 for Mata2024.Bridges.positiveTimeTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:48:12.583016+00:00
-- url     : https://prove2.me/submissions/49fab1c8-60c6-4875-abdb-f451987c7518

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (q : ℝ) :
    (volume.restrict (Ioi (0:ℝ))).map (fun t : ℝ => q+t) = volume.restrict (Ioi q) := by
  have hm : Measurable (fun t : ℝ => q+t) := measurable_const.add measurable_id
  have hM : MeasurePreserving (fun t : ℝ => q+t) volume volume :=
    measurePreserving_add_left volume q
  ext s hs
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hs.preimage hm),Measure.restrict_apply hs]
  have h : (fun t : ℝ => q+t) ⁻¹' s ∩ Ioi (0:ℝ) =
      (fun t : ℝ => q+t) ⁻¹' (s ∩ Ioi q) := by
    ext x
    simp [show q < q+x ↔ 0 < x by exact lt_add_iff_pos_right q]
  rw [h,← Measure.map_apply hm (hs.inter measurableSet_Ioi),hM.map_eq]
