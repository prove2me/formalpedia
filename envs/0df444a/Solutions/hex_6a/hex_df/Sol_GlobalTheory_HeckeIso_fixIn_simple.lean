-- Prove2me | solution 1 for GlobalTheory.HeckeIso.fixIn_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:51.11083+00:00
-- url     : https://prove2.me/submissions/2c51318d-38a6-48ec-87dc-4944dbeebeb5

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_40.hex_82.Thm_GlobalTheory_HeckeIso_exists_avg
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_HeckeIso_stable_all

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
theorem _root_.solution (H : PlaceSys Gv Gc J) (horb : ∀ x, ((fun k => ρ k x) '' (J : Set G)).Finite)
    {S : Submodule ℂ V} (hS : Irr ρ S) (Y : Submodule ℂ V) (hY : Y ≤ fixIn ρ J S)
    (hst : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ x ∈ Y, c x ∈ Y) : Y = ⊥ ∨ Y = fixIn ρ J S := by
  obtain ⟨P, hP⟩ := exists_avg ρ J horb
  have hall := stable_all H horb hP (Y.prod Y) (fun z hz => ⟨(hY hz.1).2, (hY hz.2).2⟩)
    (fun v c hc z hz => ⟨hst v c hc _ hz.1, hst v c hc _ hz.2⟩)
  let Z : Submodule ℂ V :=
    { carrier := {s | s ∈ S ∧ ∀ g, P (ρ g s) ∈ Y}
      zero_mem' := ⟨S.zero_mem, fun x => by simp⟩
      add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1, fun x => by
        rw [map_add, map_add]; exact Y.add_mem (ha.2 x) (hb.2 x)⟩
      smul_mem' := fun c a ha => ⟨S.smul_mem c ha.1, fun x => by
        rw [map_smul, map_smul]; exact Y.smul_mem c (ha.2 x)⟩ }
  have hYZ : Y ≤ Z := fun y hy => ⟨(hY hy).1, fun g => (hall g (y, y) ⟨hy, hy⟩).1⟩
  rcases hS.simple Z (fun s hs => hs.1) (fun g s hs => ⟨hS.stab g s hs.1, fun x => by
    rw [← rho_mul]; exact hs.2 _⟩) with h | h
  · exact Or.inl (le_bot_iff.1 (h ▸ hYZ))
  · refine Or.inr (le_antisymm hY fun f hf => ?_)
    have : f ∈ Z := h ▸ hf.1
    have h1 := this.2 1
    rwa [map_one, Module.End.one_apply, hP.self f hf.2] at h1
end GlobalTheory.HeckeIso
