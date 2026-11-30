-- Prove2me | solution 1 for GlobalTheory.CommDet.irr_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:07:04.314063+00:00
-- url     : https://prove2.me/submissions/89325a44-bdc6-48c9-9f48-8beffd7b1693

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_CommDet_map_le_self
import Theorems.hex_fa.hex_3d.Thm_GlobalTheory_CommDet_orbSpan_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hS : Stab C U) (hC : Comm C U) (hI : Irr C U) (hc₀ : c₀ ∈ C v)
    (hsc : ∀ a ∈ C v, ∃ μ : ℂ, ∀ x ∈ U, c₀ (a (c₀ x)) = μ • c₀ x) :
    Irr (drop C v) (U.map c₀) := by
  intro Y hY hYS
  by_cases hb : Y = ⊥
  · exact Or.inl hb
  right
  apply le_antisymm hY
  have hsp := orbSpan_eq hS hC hI (hY.trans (map_le_self hS hc₀)) hYS hb
  rw [Submodule.map_le_iff_le_comap, ← hsp, orbSpan, Submodule.span_le]
  rintro _ ⟨a, ha, y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (hY hy)
  obtain ⟨μ, hμ⟩ := hsc a ha
  show c₀ (a (c₀ x)) ∈ Y
  rw [hμ x hx]
  exact Y.smul_mem μ hy
end GlobalTheory.CommDet
