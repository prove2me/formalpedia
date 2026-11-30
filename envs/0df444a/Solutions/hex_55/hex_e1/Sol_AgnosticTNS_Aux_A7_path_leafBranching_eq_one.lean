-- Prove2me | solution 1 for AgnosticTNS.Aux.A7.path_leafBranching_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:53:21.401374+00:00
-- url     : https://prove2.me/submissions/b91d022f-d5e0-448f-a0f7-120f7119801e

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open Classical
namespace AgnosticTNS.Aux.A7pf

/-- children of `v` when rooted at `ℓ` -/
lemma children_card_le (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (ℓ v : Fin n)
    (hℓ : T.degree ℓ = 1) (h2 : 2 ≤ T.maxDegree) :
    (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card + 1 ≤ T.maxDegree := by
  have hsub : (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1) ⊆
      T.neighborFinset v := by
    intro u hu; simp only [Finset.mem_filter] at hu; simpa using hu.2.1
  by_cases hv : v = ℓ
  · subst hv
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hℓ] at this
    omega
  · -- predecessor
    have hd : T.dist ℓ v ≠ 0 := by
      intro h0
      rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h0 with h | h
      · exact hv h.symm
      · exact h (hT.connected.preconnected ℓ v)
    obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hd
    cases hr : q.reverse with
    | nil => exact absurd rfl hv
    | cons hadj rest =>
      rename_i p
      have hlen : rest.length + 1 = T.dist ℓ v := by
        have := congrArg SimpleGraph.Walk.length hr
        simp [SimpleGraph.Walk.length_reverse] at this; omega
      have hdp : T.dist ℓ p ≤ rest.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le rest
      have hp_not : p ∉ (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ h; omega
      have hsub2 : (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1) ⊆
          (T.neighborFinset v).erase p := by
        intro u hu
        rw [Finset.mem_erase]
        exact ⟨fun h => hp_not (h ▸ hu), hsub hu⟩
      have hpn : p ∈ T.neighborFinset v := by simpa using hadj
      have := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem hpn, SimpleGraph.card_neighborFinset_eq_degree] at this
      have := T.degree_le_maxDegree v
      have : 1 ≤ T.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨p, hpn⟩
      omega


lemma sup_eq_one (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ 2)
    (ℓ : Fin n) (hℓ : T.degree ℓ = 1) :
    (Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) = 1 := by
  have hmax : T.maxDegree ≤ 2 := T.maxDegree_le_of_forall_degree_le 2 hdeg
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    by_cases h2 : 2 ≤ T.maxDegree
    · have := children_card_le n T hT ℓ v hℓ h2; omega
    · have hsub : (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1) ⊆
          T.neighborFinset v := by
        intro u hu; simp only [Finset.mem_filter] at hu; simpa using hu.2.1
      have := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      have := T.degree_le_maxDegree v
      omega
  · have hpos : 0 < T.degree ℓ := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    rw [SimpleGraph.mem_neighborFinset] at hc
    have hmem : c ∈ (Finset.univ.filter fun u => T.Adj ℓ u ∧ T.dist ℓ u = T.dist ℓ ℓ + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self, zero_add]
      exact ⟨hc, SimpleGraph.dist_eq_one_iff_adj.mpr hc⟩
    have h1 : 1 ≤ (Finset.univ.filter fun u => T.Adj ℓ u ∧ T.dist ℓ u = T.dist ℓ ℓ + 1).card :=
      Finset.card_pos.2 ⟨c, hmem⟩
    exact le_trans h1 (Finset.le_sup (f := fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card)
      (Finset.mem_univ ℓ))

end AgnosticTNS.Aux.A7pf

open AgnosticTNS AgnosticTNS.Aux.A7pf in
theorem solution (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hT : T.IsTree)
    (hdeg : ∀ v, T.degree v ≤ 2) : leafBranching T = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hset : {b | ∃ ℓ, T.degree ℓ = 1 ∧ b = Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card} = {1} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ℓ', hℓ', rfl⟩; exact sup_eq_one n T hT hdeg ℓ' hℓ'
    · rintro rfl; exact ⟨ℓ, hℓ, (sup_eq_one n T hT hdeg ℓ hℓ).symm⟩
  unfold leafBranching
  simp only [hset, csInf_singleton]
