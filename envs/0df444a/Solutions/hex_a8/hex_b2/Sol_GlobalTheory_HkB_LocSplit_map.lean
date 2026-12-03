-- Prove2me | solution 1 for GlobalTheory.HkB.LocSplit.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:56:20.706402+00:00
-- url     : https://prove2.me/submissions/47580bee-d949-4ef8-a514-96ba800b6ac9

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge
namespace GlobalTheory.HkB
namespace LocSplit
theorem _root_.solution {G H : Type} [Group G] [Group H] {J L : Subgroup G} (h : LocSplit J L) (e : G ≃* H) :
    LocSplit (J.map e.toMonoidHom) (L.map e.toMonoidHom) := by
  intro k hk
  obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₁L, hsplit, hc⟩ := h k' hk'
  refine ⟨e.toMonoidHom k₁, Subgroup.mem_map_of_mem _ hk₁, e.toMonoidHom k₂, Subgroup.mem_map_of_mem _ hk₂,
    Subgroup.mem_map_of_mem _ hk₁L, by rw [hsplit, map_mul], ?_⟩
  intro l hl
  obtain ⟨l', hl', rfl⟩ := Subgroup.mem_map.1 hl
  exact (hc l' hl').map e.toMonoidHom
end LocSplit
end GlobalTheory.HkB
