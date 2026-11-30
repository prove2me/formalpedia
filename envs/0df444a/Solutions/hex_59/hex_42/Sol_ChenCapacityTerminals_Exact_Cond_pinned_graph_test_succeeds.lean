-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.pinned_graph_test_succeeds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:09.849628+00:00
-- url     : https://prove2.me/submissions/29da999c-346a-47de-a6f0-33204493125c

import Theorems.hex_03.hex_64.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (P A : Finset ℕ) (hPA : P ⊆ A) (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η)
    -- inequality (2) at rate η for every nonroot set avoiding the probes P
    (h2 : ∀ X ⊆ G.vertices \ {r}, Disjoint X P → η * (mass b X : ℝ) ≤ cut G X)
    (z : ℕ) (hz : z ∉ G.vertices) :
    -- identify A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- the conditioning test network on the contracted graph
    let T : Network := ⟨insert z R.vertices, R.arcs ++ (R.vertices \ {r}).toList.map
        fun v => (⟨v, z, η * b v⟩ : Arc)⟩
    -- every remaining sink side keeps its original capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... the contracted graph is conditioned at rate η ...
    Conditioned R r b η ∧
    -- ... and the single oracle test on it saturates every added arc
    cut T (O ⟨T, r, z⟩).shore = η * (mass b C : ℝ) := by
  intro C R T
  have hrC : r ∉ C := by simp [C]
  have hcut : ∀ X ⊆ C, cut R X = cut G X := (redirect_restriction G r C (fun _ => 0) hV hrC).1
  have hRV : R.Valid := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter] at he
    obtain ⟨e', ⟨he', hh⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem (by simpa using hh), (hV e' he').2.2⟩
    dsimp only
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRC : R.vertices \ {r} = C := by
    ext x
    simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd h hx
      · exact h
    · intro h; exact ⟨Or.inr h, fun hx => hrC (hx ▸ h)⟩
  have hcond : Conditioned R r b η := by
    intro X hX
    rw [hRC] at hX
    rw [hcut X hX]
    refine h2 X (fun x hx => ?_) ?_
    · have := hX hx
      simp only [C, mem_sdiff, mem_union, mem_singleton, not_or] at this
      exact mem_sdiff.2 ⟨this.1, by rw [mem_singleton]; exact this.2.2⟩
    · rw [Finset.disjoint_left]
      intro x hx hxP
      have := hX hx
      simp only [C, mem_sdiff, mem_union, mem_singleton, not_or] at this
      exact this.2.1 (hPA hxP)
  have hzR : z ∉ R.vertices := by
    simp only [R, mem_insert, not_or]
    exact ⟨fun h => hz (h ▸ hr), fun h => hz (mem_sdiff.1 h).1⟩
  obtain ⟨-, hle, hiff⟩ :=
    ChenCapacityTerminals.Exact.Cond.conditioning_one_oracle_call O hO R hRV r (mem_insert_self r C) z hzR b η hη
  refine ⟨hcut, hcond, ?_⟩
  rw [← hRC]
  exact le_antisymm hle (hiff.1 hcond)
