-- Prove2me | solution 1 for SPGT.MinImp.minimum_imperfect_chi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:31:45.788532+00:00
-- url     : https://prove2.me/submissions/102654ed-a022-462e-94b6-d2ef69b81406

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace MI1

variable {V W : Type*}

theorem cliqueNum_le_of_emb [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hc : H.IsClique ((s.map f.toEmbedding : Finset W) : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have : a' ≠ b' := fun h => hab (by rw [h])
    exact (f.map_adj_iff).2 (hs.1 ha' hb' this)
  have := hc.card_le_cliqueNum
  simpa [hs.2] using this

theorem chromaticNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

theorem cliqueNum_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_emb e.toEmbedding) (cliqueNum_le_of_emb e.symm.toEmbedding)

def complEmb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) : Gᶜ ↪g Hᶜ :=
  ⟨f.toEmbedding, by
    intro a b
    simp only [SimpleGraph.compl_adj, RelEmbedding.coe_toEmbedding]
    rw [f.map_adj_iff, f.injective.ne_iff]⟩

theorem isHole_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {l : List V}
    (h : IsHole G l) : IsHole H (l.map f) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, hnd.map f.injective, ?_⟩
  intro i j
  have hi : i.val < l.length := by simpa using i.2
  have hj : j.val < l.length := by simpa using j.2
  have := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at this ⊢
  rw [f.map_adj_iff]
  exact this

theorem isBerge_of_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : IsBerge H) :
    IsBerge G := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · simpa using hH.1 _ (isHole_map f hc)
  · simpa using hH.2 _ (isHole_map (complEmb f) hc)

/-- Berge graphs with fewer vertices than a minimum imperfect graph are `χ = ω`. -/
theorem chi_eq_of_small [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) [Fintype W] (H : SimpleGraph W) (hW : Fintype.card W < Fintype.card V)
    (hH : IsBerge H) : H.chromaticNumber = (H.cliqueNum : ℕ∞) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let i1 : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  have hB : IsBerge (H.map e.toEmbedding) := isBerge_of_emb i1.symm.toEmbedding hH
  have hP := hG.2.2 _ hW _ hB Set.univ
  let i2 := SimpleGraph.induceUnivIso (H.map e.toEmbedding)
  rw [chromaticNumber_eq_of_iso i2, cliqueNum_eq_of_iso i2] at hP
  rw [chromaticNumber_eq_of_iso i1, cliqueNum_eq_of_iso i1]
  exact hP

theorem minimum_imperfect_chi' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞)) ∧
    G.chromaticNumber ≠ (G.cliqueNum : ℕ∞) := by
  classical
  have key : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞) := by
    intro X hX
    obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
      by_contra h; push Not at h; exact hX (Set.eq_univ_iff_forall.2 h)
    have hlt : Fintype.card X < Fintype.card V := Fintype.card_subtype_lt hv
    exact chi_eq_of_small hG (G.induce X) hlt (isBerge_of_emb (SimpleGraph.Embedding.induce X) hG.1)
  refine ⟨key, fun h => hG.2.1 ?_⟩
  intro X
  by_cases hX : X = Set.univ
  · subst hX
    let i := SimpleGraph.induceUnivIso G
    rw [chromaticNumber_eq_of_iso i, cliqueNum_eq_of_iso i]; exact h
  · exact key X hX

end MI1

open MI1

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞)) ∧
    G.chromaticNumber ≠ (G.cliqueNum : ℕ∞) :=
  minimum_imperfect_chi' G hG
