-- Prove2me | solution 1 for BorsukRetracts.isANE_of_isRetract
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:17:33.730481+00:00
-- url     : https://prove2.me/submissions/b876dfda-c436-4beb-b5c1-b0cf1dba3d8d

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v
namespace BorsukRetracts
theorem _root_.solution {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE K Y)
    {A : Set Y} (hA : IsRetract A) : IsANE K A := by
  obtain ⟨r, hr⟩ := hA
  intro X _ hK B hB f
  obtain ⟨U, hU, hBU, F, hF⟩ := hY X hK B hB ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp f)
  refine ⟨U, hU, hBU, r.comp F, fun a => ?_⟩
  rw [ContinuousMap.comp_apply, hF]
  exact hr (f a)
end BorsukRetracts
