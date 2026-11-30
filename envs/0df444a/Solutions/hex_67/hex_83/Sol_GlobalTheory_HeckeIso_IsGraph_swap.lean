-- Prove2me | solution 1 for GlobalTheory.HeckeIso.IsGraph.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:42.558992+00:00
-- url     : https://prove2.me/submissions/e7f38c42-e1d0-4a8a-b4ac-fbf1f51b79bf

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
variable {ρ : G →* Module.End ℂ V}
namespace GlobalTheory.HeckeIso
namespace IsGraph
theorem _root_.solution {H : Subgroup G} {S₁ S₂ : Submodule ℂ V} {X : Submodule ℂ (V × V)} (h : IsGraph ρ H S₁ S₂ X) :
    IsGraph ρ H S₂ S₁ (X.comap (LinearEquiv.prodComm ℂ V V).toLinearMap) where
  ne := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne
    refine (Submodule.ne_bot_iff _).2 ⟨z.swap, hz, fun e => hz0 ?_⟩
    simpa using congrArg Prod.swap e
  mem := fun z hz => (h.mem _ hz).symm
  stab := fun x hx z hz => h.stab x hx _ hz
  inj₁ := fun u hu => h.inj₂ u hu
  inj₂ := fun u hu => h.inj₁ u hu
end IsGraph
end GlobalTheory.HeckeIso
