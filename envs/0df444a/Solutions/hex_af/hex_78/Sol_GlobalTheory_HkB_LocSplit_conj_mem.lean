-- Prove2me | solution 1 for GlobalTheory.HkB.LocSplit.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:55:39.098994+00:00
-- url     : https://prove2.me/submissions/4858d783-6a05-4178-b81f-05f81d3c9773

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
theorem _root_.solution {G : Type} [Group G] {J L : Subgroup G} (h : LocSplit J L) {k l : G} (hk : k ∈ J) (hl : l ∈ L) :
    k * l * k⁻¹ ∈ L := by
  obtain ⟨k₁, _, k₂, _, hk₁L, rfl, hc⟩ := h k hk
  have hcl : k₂ * l * k₂⁻¹ = l := by rw [(hc l hl).eq, mul_inv_cancel_right]
  rw [show k₁ * k₂ * l * (k₁ * k₂)⁻¹ = k₁ * (k₂ * l * k₂⁻¹) * k₁⁻¹ by group, hcl]
  exact L.mul_mem (L.mul_mem hk₁L hl) (L.inv_mem hk₁L)
end LocSplit
end GlobalTheory.HkB
