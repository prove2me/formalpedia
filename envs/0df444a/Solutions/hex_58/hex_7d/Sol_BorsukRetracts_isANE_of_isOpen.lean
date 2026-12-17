-- Prove2me | solution 1 for BorsukRetracts.isANE_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:28:04.552793+00:00
-- url     : https://prove2.me/submissions/a6978c80-0b4c-4115-b097-8439ab3f5b64

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v
namespace BorsukRetracts
theorem _root_.solution {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE K Y)
    {U : Set Y} (hU : IsOpen U) : IsANE K U := by
  intro X _ hK A hA f
  obtain ⟨V, hV, hAV, F, hF⟩ := hY X hK A hA ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp f)
  let W : Set X := {x | ∃ hx : x ∈ V, F ⟨x, hx⟩ ∈ U}
  have hWo : IsOpen W := by
    have : W = Subtype.val '' (F ⁻¹' U) := by
      ext x; constructor
      · rintro ⟨hx, hxU⟩; exact ⟨⟨x, hx⟩, hxU, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyU, rfl⟩; exact ⟨hy, hyU⟩
    rw [this]; exact hV.isOpenMap_subtype_val _ (hU.preimage F.continuous)
  have hAW : A ⊆ W := fun a ha => ⟨hAV ha, by rw [hF ⟨a, ha⟩]; exact (f ⟨a, ha⟩).2⟩
  refine ⟨W, hWo, hAW, ⟨fun x => ⟨F ⟨x.1, x.2.fst⟩, x.2.snd⟩, ?_⟩, fun a => ?_⟩
  · exact (F.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  · apply Subtype.ext
    exact hF a
end BorsukRetracts
