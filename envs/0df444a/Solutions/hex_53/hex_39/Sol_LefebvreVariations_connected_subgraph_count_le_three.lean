-- Prove2me | solution 1 for LefebvreVariations.connected_subgraph_count_le_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:13:20.87531+00:00
-- url     : https://prove2.me/submissions/9031ae20-584c-46ba-99dc-15a3db848777

import Mathlib

open Classical in
theorem walk_two_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v u : V} (p : G.Walk v u) (hp : p.length ≤ 2) :
    u ∈ insert v ((G.neighborFinset v).biUnion fun a => insert a (G.neighborFinset a)) := by
  match p, hp with
  | .nil, _ => simp
  | .cons h .nil, _ =>
    simp only [Finset.mem_insert, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    exact Or.inr ⟨_, h, Or.inl rfl⟩
  | .cons h (.cons h' .nil), _ =>
    simp only [Finset.mem_insert, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    exact Or.inr ⟨_, h, Or.inr h'⟩
  | .cons _ (.cons _ (.cons _ _)), hp => simp [SimpleGraph.Walk.length_cons] at hp

open Classical in
theorem ball_card_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    (insert v ((G.neighborFinset v).biUnion fun a => insert a (G.neighborFinset a))).card
      ≤ (Δ + 1) ^ 2 := by
  have h1 := Finset.card_insert_le v
    ((G.neighborFinset v).biUnion fun a => insert a (G.neighborFinset a))
  have h2 : ((G.neighborFinset v).biUnion fun a => insert a (G.neighborFinset a)).card
      ≤ Δ * (Δ + 1) := by
    calc _ ≤ ∑ a ∈ G.neighborFinset v, (insert a (G.neighborFinset a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ G.neighborFinset v, (Δ + 1) := by
          apply Finset.sum_le_sum
          intro a _
          calc _ ≤ (G.neighborFinset a).card + 1 := Finset.card_insert_le _ _
            _ ≤ Δ + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact Nat.add_le_add_right (hΔ a) 1
      _ = (G.neighborFinset v).card * (Δ + 1) := by simp
      _ ≤ Δ * (Δ + 1) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact Nat.mul_le_mul_right _ (hΔ v)
  nlinarith

open Classical in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (V₂ : Finset V) (m : ℕ) (hm : m ≤ 3) :
    (Finset.univ.filter fun S : Finset V =>
        S.card = m ∧ (S ∩ V₂).Nonempty ∧ (G.induce (S : Set V)).Connected).card ≤
      V₂.card * (Δ + 1) ^ (2 * m) := by
  set B : V → Finset V := fun v =>
    insert v ((G.neighborFinset v).biUnion fun a => insert a (G.neighborFinset a)) with hB
  have hsub : (Finset.univ.filter fun S : Finset V =>
        S.card = m ∧ (S ∩ V₂).Nonempty ∧ (G.induce (S : Set V)).Connected) ⊆
      V₂.biUnion fun v => (B v).powersetCard m := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hcard, ⟨v, hv⟩, hconn⟩ := hS
    rw [Finset.mem_inter] at hv
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    refine ⟨v, hv.2, ?_, hcard⟩
    intro u hu
    obtain ⟨p⟩ := hconn.preconnected (⟨v, hv.1⟩ : (S : Set V)) ⟨u, hu⟩
    let q := p.toPath
    have hlen : q.1.length < S.card := by
      have := q.2.length_lt
      simpa using this
    let w := q.1.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
    have hw : w.length ≤ 2 := by
      simp only [w, SimpleGraph.Walk.length_map]; omega
    exact walk_two_mem G w hw
  calc _ ≤ (V₂.biUnion fun v => (B v).powersetCard m).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V₂, ((B v).powersetCard m).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ V₂, (Δ + 1) ^ (2 * m) := by
        apply Finset.sum_le_sum
        intro v _
        rw [Finset.card_powersetCard, pow_mul]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ball_card_le G Δ hΔ v) m)
    _ = V₂.card * (Δ + 1) ^ (2 * m) := by simp
