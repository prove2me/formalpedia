-- Prove2me | solution 1 for DiestelGraphTheory.plane_tree_one_face
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:56:43.849843+00:00
-- url     : https://prove2.me/submissions/22391ec8-5283-403a-aae9-0dc4cf294f1e

import Theorems.hex_9f.hex_6b.Thm_DiestelGraphTheory_plane_tree_complement_preconnected
import Theorems.hex_dd.hex_db.Thm_DiestelGraphTheory_linkedIn_of_isOpen_isPreconnected

open Set DiestelGraphTheory

theorem solution (G : PlaneGraph) (hT : G.toSimpleGraph.IsTree) :
    Nat.card G.faces = 1 := by
  have hCompact : IsCompact G.pointSet := by
    refine G.V_finite.isCompact.union (G.E_finite.isCompact_sUnion ?_)
    intro e he
    obtain ⟨_, _, _, _, _, f, hf, hr, _, _⟩ := G.edge_isArc e he
    rw [← hr]
    exact isCompact_range hf.continuous
  have hNonempty : G.pointSetᶜ.Nonempty := by
    by_contra hn
    have hU : G.pointSet = univ := Set.eq_univ_of_forall fun x => by
      by_contra hx
      exact hn ⟨x, hx⟩
    rw [hU] at hCompact
    exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hCompact)
  have linked (a b : ℝ × ℝ) (ha : a ∈ G.pointSetᶜ) (hb : b ∈ G.pointSetᶜ) :
      LinkedIn G.pointSetᶜ a b :=
    linkedIn_of_isOpen_isPreconnected _ hCompact.isClosed.isOpen_compl
      (plane_tree_complement_preconnected G hT) a b ha hb
  have hRegion (a : ℝ × ℝ) (ha : a ∈ G.pointSetᶜ) :
      {b | b ∈ G.pointSetᶜ ∧ LinkedIn G.pointSetᶜ a b} = G.pointSetᶜ := by
    ext b
    exact ⟨And.left, fun hb => ⟨hb, linked a b ha hb⟩⟩
  have hFaces : G.faces = {G.pointSetᶜ} := by
    ext F
    change F ∈ regions G.pointSetᶜ ↔ F ∈ ({G.pointSetᶜ} : Set (Set (ℝ × ℝ)))
    constructor
    · rintro ⟨a, ha, hF⟩
      exact Set.mem_singleton_iff.mpr (hF.trans (hRegion a ha))
    · intro hF
      obtain ⟨a, ha⟩ := hNonempty
      exact ⟨a, ha, (Set.mem_singleton_iff.mp hF).trans (hRegion a ha).symm⟩
  rw [hFaces]
  exact Set.ncard_singleton _
