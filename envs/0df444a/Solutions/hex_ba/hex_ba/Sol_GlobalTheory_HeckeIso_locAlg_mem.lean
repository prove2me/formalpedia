-- Prove2me | solution 1 for GlobalTheory.HeckeIso.locAlg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:50.954807+00:00
-- url     : https://prove2.me/submissions/0f3e2270-cb9a-48df-8188-35ce9a3d1215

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
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B : Subgroup G} {d : Module.End ℂ V} (hd : d ∈ locAlg ρ A B) {S : Submodule ℂ V}
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) {x : V} (hx : x ∈ S) : d x ∈ S :=
  (hd.2 (S.prod S) (fun g _ z hz => ⟨hS g _ hz.1, hS g _ hz.2⟩) (x, x) ⟨hx, hx⟩).1
end GlobalTheory.HeckeIso
