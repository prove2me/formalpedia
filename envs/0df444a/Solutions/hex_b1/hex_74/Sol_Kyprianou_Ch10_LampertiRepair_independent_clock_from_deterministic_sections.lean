-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.independent_clock_from_deterministic_sections
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:11:20.460482+00:00
-- url     : https://prove2.me/submissions/667ed86c-17fa-4758-a9e3-56d9c4585947

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution {C D V : Type*} [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace V]
    (E : Measure C) (P : Measure D) (R : Measure V) [SFinite P] [SFinite R]
    (g : C × D → V) (hg : Measurable g)
    (hSection : ∀ᵐ c ∂ E, P.map (fun d => g (c,d)) = R) :
    (E.prod P).map (fun u => (u.1,g u)) = E.prod R := by
  ext s hs
  have hm : Measurable (fun u : C × D => (u.1, g u)) := measurable_fst.prodMk hg
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards [hSection] with c hc
  rw [← hc, Measure.map_apply (show Measurable (fun d => g (c, d)) from hg.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
  rfl
