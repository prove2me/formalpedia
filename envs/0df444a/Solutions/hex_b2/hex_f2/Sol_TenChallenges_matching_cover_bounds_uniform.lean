-- Prove2me | solution 1 for TenChallenges.matching_cover_bounds_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:10:40.809807+00:00
-- url     : https://prove2.me/submissions/583f1a7b-a7f0-48de-90d3-0e0add90be3d

import Definitions.hex_44.hex_02.Def_TenChallenges_Hypergraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset

theorem solution {V : Type*} [DecidableEq V] (H : FinHypergraph V)
    (r : ℕ) (hr : 0 < r) (hunif : H.IsUniform r) :
    H.matchingNumber ≤ H.coverNumber ∧ H.coverNumber ≤ r * H.matchingNumber := by
  classical
  let sizes : Set ℕ := {n | ∃ M : Finset (Finset V), H.IsMatching M ∧ M.card = n}
  have hzero : 0 ∈ sizes := ⟨∅, by simp [FinHypergraph.IsMatching], rfl⟩
  have hbound : BddAbove sizes := by
    refine ⟨H.vertices.powerset.card, ?_⟩
    rintro _ ⟨M, hm, rfl⟩
    apply card_le_card
    intro e he
    exact mem_powerset.mpr (H.edges_subset_vertices e (hm.1 e he))
  obtain ⟨M, hm, hM⟩ := Nat.sSup_mem ⟨0, hzero⟩ hbound
  change M.card = H.matchingNumber at hM
  have hne (e : Finset V) (he : e ∈ H.edges) : e.Nonempty :=
    card_pos.mp ((hunif e he).symm ▸ hr)
  have cover : H.IsVertexCover (M.biUnion id) := by
    constructor
    · intro v hv
      obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
      exact H.edges_subset_vertices e (hm.1 e he) hve
    · intro e he
      by_contra! h
      have disj (d : Finset V) (hd : d ∈ M) : Disjoint e d := by
        apply Finset.disjoint_left.mpr
        intro v hve hvd
        exact h v (mem_biUnion.mpr ⟨d, hd, hvd⟩) hve
      have hem : e ∉ M := by
        intro hem
        obtain ⟨v, hv⟩ := hne e he
        exact Finset.disjoint_left.mp (disj e hem) hv hv
      have hi : H.IsMatching (insert e M) := by
        constructor
        · intro d hd
          rcases mem_insert.mp hd with rfl | hd
          · exact he
          · exact hm.1 d hd
        · intro d hd g hg hne'
          by_cases hde : d = e
          · subst d
            exact disj g (mem_of_mem_insert_of_ne hg (Ne.symm hne'))
          · have hdM := mem_of_mem_insert_of_ne hd hde
            by_cases hge : g = e
            · subst g
              exact (disj d hdM).symm
            · exact hm.2 d hdM g (mem_of_mem_insert_of_ne hg hge) hne'
      have hle : (insert e M).card ≤ sSup sizes :=
        le_csSup hbound ⟨_, hi, rfl⟩
      rw [card_insert_of_notMem hem] at hle
      change M.card + 1 ≤ H.matchingNumber at hle
      omega
  constructor
  · obtain ⟨C, hC, hcard⟩ := Nat.sInf_mem
        (s := {n | ∃ C : Finset V, H.IsVertexCover C ∧ C.card = n})
        ⟨_, M.biUnion id, cover, rfl⟩
    change C.card = H.coverNumber at hcard
    rw [← hM, ← hcard]
    rw [← Finset.card_attach]
    let v (e : {e // e ∈ M}) := (hC.2 e.1 (hm.1 e.1 e.2)).choose
    have spec (e : {e // e ∈ M}) : v e ∈ C ∧ v e ∈ e.val :=
      (hC.2 e.1 (hm.1 e.1 e.2)).choose_spec
    apply Finset.card_le_card_of_injOn v
    · intro e _
      exact (spec e).1
    · intro e _ d _ hed
      apply Subtype.ext
      by_contra hne'
      exact Finset.disjoint_left.mp (hm.2 e.1 e.2 d.1 d.2 hne') (spec e).2 (hed ▸ (spec d).2)
  · calc
      H.coverNumber ≤ (M.biUnion id).card := Nat.sInf_le ⟨_, cover, rfl⟩
      _ ≤ ∑ e ∈ M, e.card := Finset.card_biUnion_le
      _ = ∑ _e ∈ M, r := Finset.sum_congr rfl fun e he => hunif e (hm.1 e he)
      _ = r * H.matchingNumber := by
        rw [Finset.sum_const, ← hM]
        change M.card * r = r * M.card
        exact Nat.mul_comm _ _
