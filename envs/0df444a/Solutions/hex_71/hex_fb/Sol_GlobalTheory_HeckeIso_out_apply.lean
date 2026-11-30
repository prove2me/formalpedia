-- Prove2me | solution 1 for GlobalTheory.HeckeIso.out_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:49.358566+00:00
-- url     : https://prove2.me/submissions/56af2dbb-d916-455c-b4fa-855a3c491b60

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HeckeIso
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N : Subgroup G) {x : V} (hx : ∀ s ∈ N, ρ s x = x) (g : G) :
    ρ (g : G ⧸ N).out x = ρ g x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hh, map_mul, Module.End.mul_apply, hx _ h.2]
end GlobalTheory.HeckeIso
