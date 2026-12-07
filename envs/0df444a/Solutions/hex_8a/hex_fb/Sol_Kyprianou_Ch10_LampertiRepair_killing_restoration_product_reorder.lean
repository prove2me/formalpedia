-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.killing_restoration_product_reorder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:19:46.341983+00:00
-- url     : https://prove2.me/submissions/dd00d1c8-0763-4e53-b072-7a367743975b

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false

theorem solution {D C N : Type*} [MeasurableSpace D] [MeasurableSpace C] [MeasurableSpace N]
    (P : Measure D) (E : Measure C) (Q : Measure N)
    [SFinite P] [SFinite E] [SFinite Q] :
    MeasurePreserving (fun w : (D × C) × N => (w.1.2,w.1.1,w.2))
      ((P.prod E).prod Q) (E.prod (P.prod Q)) := by
  let f : (D × C) × N → (C × D) × N := Prod.map Prod.swap id
  have hf : Measurable f := measurable_swap.prodMap measurable_id
  have hm : ((P.prod E).prod Q).map f = (E.prod P).prod Q := by
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
  exact (measurePreserving_prodAssoc E P Q).comp ⟨hf,hm⟩
