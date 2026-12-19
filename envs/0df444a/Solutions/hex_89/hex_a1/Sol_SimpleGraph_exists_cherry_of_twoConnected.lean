-- Prove2me | solution 1 for SimpleGraph.exists_cherry_of_twoConnected
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:45:08.982639+00:00
-- url     : https://prove2.me/submissions/6a491044-d869-48a4-bb72-9391eddc3962

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_ec.hex_1c.Thm_SimpleGraph_exists_cherry_caseA
import Theorems.hex_14.hex_33.Thm_SimpleGraph_exists_two_disjoint_minimal_cutComps
import Theorems.hex_95.hex_26.Thm_SimpleGraph_connected_compl_pair_of_cutComp

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  let H := G.induce ({u}ᶜ : Set V)
  by_cases hH2 : ∀ w : ({u}ᶜ : Set V), (H.induce ({w}ᶜ)).Connected
  · exact exists_cherry_caseA hconn hreg hclique hH2
  · push Not at hH2
    obtain ⟨c₀, hc₀⟩ := hH2
    have hV_ge : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
      have hc := Finset.card_le_card (show G.neighborFinset u ⊆ Finset.univ.erase u from fun z hz ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne', Finset.mem_univ z⟩)
      rw [card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ] at hc
      have hcompl : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
          Finset.card_singleton]
      omega
    obtain ⟨c₁, c₂, S₁, S₂, hS₁, hS₂, hS₂_sub, hHx_all, hHy_all⟩ :=
      exists_two_disjoint_minimal_cutComps (h2conn u) hV_ge hc₀
    have hex_adj_u : ∀ (c : ({u}ᶜ : Set V)) (S : Finset ({u}ᶜ : Set V)),
        IsCutComp H c S → ∃ x ∈ S, G.Adj u x.1 := by
      intro c S hS
      by_contra hnone; push Not at hnone
      obtain ⟨a, haS⟩ := hS.nonempty
      have hac : a.1 ≠ c.1 := fun h ↦ hS.notMem (Subtype.ext h ▸ haS)
      have huc : u ≠ c.1 := fun h ↦ c.2 (h ▸ Set.mem_singleton u)
      obtain ⟨p⟩ := h2conn c.1 ⟨a.1, hac⟩ ⟨u, huc⟩
      let T : Set ({c.1}ᶜ : Set V) := {z | ∃ hz : z.1 ≠ u, (⟨z.1, hz⟩ : ({u}ᶜ : Set V)) ∈ S}
      obtain ⟨p₁, ⟨hp₁u, hp₁S⟩, p₂, hp₂T, hp₁₂⟩ :=
        exists_adj_mem_notMem_of_walk (S := T) p ⟨a.2, haS⟩ (fun ⟨h, _⟩ ↦ h rfl)
      have hp₁₂' : G.Adj p₁.1 p₂.1 := hp₁₂
      by_cases hp₂u : p₂.1 = u
      · rw [hp₂u] at hp₁₂'; exact hnone ⟨p₁.1, hp₁u⟩ hp₁S hp₁₂'.symm
      · rcases hS.boundary ⟨p₁.1, hp₁u⟩ hp₁S ⟨p₂.1, hp₂u⟩ hp₁₂' with heq | hmem
        · exact p₂.2 (congrArg Subtype.val heq)
        · exact hp₂T ⟨hp₂u, hmem⟩
    obtain ⟨x, hxS₁, hux⟩ := hex_adj_u c₁ S₁ hS₁
    obtain ⟨y, hyS₂, huy⟩ := hex_adj_u c₂ S₂ hS₂
    have hyR : y ≠ c₁ ∧ y ∉ S₁ := hS₂_sub y hyS₂
    exact ⟨u, x.1, y.1, hux, huy, fun h ↦ hyR.2 (Subtype.ext h ▸ hxS₁),
      fun h ↦ (hS₁.boundary x hxS₁ y h).elim hyR.1 hyR.2,
      connected_compl_pair_of_cutComp hk (hreg u) hS₁ hxS₁ hyR.1 hyR.2
        (hHx_all x hxS₁) (hHy_all y hyS₂)⟩
