-- Prove2me | solution 1 for AgnosticTNS.Aux.LB.leafBranching_succ_le_maxDegree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:08.340732+00:00
-- url     : https://prove2.me/submissions/d46f4180-f0b4-4354-9f96-bf1c17245b2e

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open Classical
namespace AgnosticTNS.Aux.LBpf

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

lemma two_le_maxDegree (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 3 ≤ n) (hT : T.IsTree) :
    2 ≤ T.maxDegree := by
  by_contra h
  push Not at h
  have hdeg : ∀ v, T.degree v ≤ 1 := fun v => by
    have := T.degree_le_maxDegree v; omega
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hcard := hT.card_edgeFinset
  have hle : ∑ v, T.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  rw [Fintype.card_fin] at hcard
  omega

end AgnosticTNS.Aux.LBpf

open AgnosticTNS AgnosticTNS.Aux.LBpf in
theorem solution (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hT : T.IsTree) : leafBranching T + 1 ≤ T.maxDegree := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
  have h2 := two_le_maxDegree n T hn hT
  have hmem : (Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) ∈
      {b | ∃ ℓ, T.degree ℓ = 1 ∧ b = Finset.univ.sup fun v =>
        (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card} :=
    ⟨ℓ, hℓ, rfl⟩
  have hle : leafBranching T ≤ Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card := by
    unfold leafBranching
    convert Nat.sInf_le hmem
  have hsup : (Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) + 1 ≤
      T.maxDegree := by
    have : (Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) ≤ T.maxDegree - 1 :=
      Finset.sup_le fun v _ => by have := children_card_le n T hT ℓ v hℓ h2; omega
    omega
  omega
