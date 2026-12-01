-- Prove2me | solution 1 for Furedi.furedi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:25:24.293344+00:00
-- url     : https://prove2.me/submissions/a5abbb4a-7a41-434e-9859-9e10437ac023

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Theorems.hex_41.hex_52.Thm_Furedi_card_edgeSet_add_le
public import Theorems.hex_d1.hex_47.Thm_Furedi_ncard_comap_le_turanNumber

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p) (hG : G.CliqueFree (p + 1))
    (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable p ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard + t := by
  obtain ⟨f, hf⟩ := card_edgeSet_add_le G hp hG
  have hK := ncard_comap_le_turanNumber f
  refine ⟨G ⊓ (⊤ : SimpleGraph (Fin p)).comap f, inf_le_left, ?_, ?_⟩
  · have hc : ((⊤ : SimpleGraph (Fin p)).comap f).Colorable p := by
      simpa using (Coloring.mk f (fun h => by simpa using h) :
        ((⊤ : SimpleGraph (Fin p)).comap f).Coloring (Fin p)).colorable
    exact hc.mono_left inf_le_right
  · have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard G.edgeSet
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet
    rw [← edgeSet_inf, ← edgeSet_sdiff] at hsplit
    omega
end Furedi
