-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.stopped_readout_product_from_event_factors
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:42.652357+00:00
-- url     : https://prove2.me/submissions/e9f1d5d8-1be8-4d1a-a3cb-0100cc58b51c

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (D : Set Ω) (H : Ω → S) (W : Ω → V)
    (hH : Measurable H) (hW : Measurable W)
    (hE : ∀ (A : Set S) (B : Set V), MeasurableSet A → MeasurableSet B →
      P (((H ⁻¹' A) ∩ D) ∩ W ⁻¹' B) = P ((H ⁻¹' A) ∩ D) * Q B) :
    (P.restrict D).map (fun w => (H w,W w)) =
      ((P.restrict D).map H).prod Q := by
  let R := P.restrict D
  let G := fun w => (H w,W w)
  have hG : Measurable G := hH.prodMk hW
  letI : IsFiniteMeasure (R.map G) := Measure.isFiniteMeasure_map R _
  change R.map G = (R.map H).prod Q
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hG (hA.prod hB), Measure.prod_prod, Measure.map_apply hH hA]
  have hP : G ⁻¹' (A ×ˢ B) = (H ⁻¹' A) ∩ W ⁻¹' B := rfl
  change P.restrict D (G ⁻¹' (A ×ˢ B)) = P.restrict D (H ⁻¹' A) * Q B
  rw [hP,Measure.restrict_apply ((hH hA).inter (hW hB)),Measure.restrict_apply (hH hA)]
  rw [show ((H ⁻¹' A) ∩ W ⁻¹' B) ∩ D = ((H ⁻¹' A) ∩ D) ∩ W ⁻¹' B by
    ext w
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩]
  exact hE A B hA hB
