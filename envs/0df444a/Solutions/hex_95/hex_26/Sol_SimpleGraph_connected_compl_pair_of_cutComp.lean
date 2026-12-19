-- Prove2me | solution 1 for SimpleGraph.connected_compl_pair_of_cutComp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:43:35.010172+00:00
-- url     : https://prove2.me/submissions/6ad958e0-250f-444a-aec9-00d76dd8dcbf

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_07.hex_ed.Thm_SimpleGraph_IsSubgraphDegenerate_of_hom_injective

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

/-- Induced embeddings preserve `SimpleGraph.IsSubgraphDegenerate` contravariantly. -/
theorem IsSubgraphDegenerate.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H ↪g G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph of a `d`-subgraph-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.induce {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (T : Set V) : (G.induce T).IsSubgraphDegenerate d :=
  h.of_embedding (Embedding.induce T)

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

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
    {k : ℕ} (hk : 3 ≤ k) {u : V} (hdeg_u : G.degree u = k)
    {c₁ x y : ({u}ᶜ : Set V)} {S₁ : Finset ({u}ᶜ : Set V)}
    (hS₁ : IsCutComp (G.induce ({u}ᶜ : Set V)) c₁ S₁)
    (hxS₁ : x ∈ S₁) (hyc₁ : y ≠ c₁) (hyS₁ : y ∉ S₁)
    (hHx : ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Connected)
    (hHy : ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Connected) :
    (G.induce ({x.1, y.1}ᶜ : Set V)).Connected := by
  classical
  have hmem_xy : ∀ {z : ({u}ᶜ : Set V)}, z ≠ x → z ≠ y → z.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    fun hzx hzy h ↦ h.elim (fun heq ↦ hzx (Subtype.ext heq)) (fun heq ↦ hzy (Subtype.ext heq))
  have hc₁_mem : c₁.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    hmem_xy (fun h ↦ hS₁.notMem (h ▸ hxS₁)) hyc₁.symm
  have hreach_H : ∀ (v : ({u}ᶜ : Set V)) (hv : v.1 ∈ ({x.1, y.1}ᶜ : Set V)),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable ⟨v.1, hv⟩ ⟨c₁.1, hc₁_mem⟩ := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
    have hvy : v ≠ y := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))
    by_cases hvS₁ : v ∈ S₁
    · obtain ⟨p⟩ := hHx ⟨v, hvx⟩ ⟨c₁, fun h ↦ hS₁.notMem (h ▸ hxS₁)⟩
      have haux : ∀ {a b : ({x}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Walk a b → ∀ (ha : a.1 ∈ S₁), b.1 ∉ S₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy a.2 (fun h ↦ hyS₁ (h ▸ ha))⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy a₁.2 (fun h ↦ hyS₁ (h ▸ ha₁))⟩
                ⟨a₂.1.1, hmem_xy a₂.2 (fun h ↦ hyS₁ (h ▸ ha₂))⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
          · rcases hS₁.boundary a₁.1 ha₁ a₂.1 ha₁₂ with hc_eq | ha₂'
            · exact Adj.reachable (show G.Adj a₁.1.1 c₁.1 from hc_eq ▸ ha₁₂)
            · exact (ha₂ ha₂').elim
      exact haux p hvS₁ hS₁.notMem
    · obtain ⟨p⟩ := hHy ⟨v, hvy⟩ ⟨c₁, hyc₁.symm⟩
      have haux : ∀ {a b : ({y}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Walk a b → ∀ (ha : a.1 ∉ S₁), b.1 = c₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy (fun h ↦ ha (h ▸ hxS₁)) a.2⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro _ rfl; exact Reachable.refl _
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · rcases hS₁.boundary a₂.1 ha₂ a₁.1 ha₁₂.symm with hc_eq | ha₁'
            · exact (by subst hc_eq; exact Reachable.refl _)
            · exact (ha₁ ha₁').elim
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy (fun h ↦ ha₁ (h ▸ hxS₁)) a₁.2⟩
                ⟨a₂.1.1, hmem_xy (fun h ↦ ha₂ (h ▸ hxS₁)) a₂.2⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
      exact haux p hvS₁ rfl
  have hreach_all : ∀ z : ({x.1, y.1}ᶜ : Set V),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable z ⟨c₁.1, hc₁_mem⟩ := by
    intro z
    by_cases hzu : z.1 = u
    · have hnot_sub : ¬ G.neighborFinset u ⊆ ({x.1, y.1} : Finset V) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdeg_u] at hc
        have : #({x.1, y.1} : Finset V) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw_nbr, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_nbr
      have hw_mem : w ∈ ({x.1, y.1}ᶜ : Set V) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hw_not
      exact (Adj.reachable (show (G.induce ({x.1, y.1}ᶜ : Set V)).Adj z ⟨w, hw_mem⟩ from by
        change G.Adj z.1 w; rw [hzu]; exact huw)).trans (hreach_H ⟨w, huw.ne'⟩ hw_mem)
    · exact hreach_H ⟨z.1, hzu⟩ z.2
  have : Nonempty ({x.1, y.1}ᶜ : Set V) := ⟨⟨c₁.1, hc₁_mem⟩⟩
  exact Connected.mk fun a b ↦ (hreach_all a).trans (hreach_all b).symm
