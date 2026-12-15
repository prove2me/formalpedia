-- Prove2me | solution 1 for WassermanFaust.SignedGraph.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:12:27.482073+00:00
-- url     : https://prove2.me/submissions/593509e8-06c0-4416-a959-411925702ee3

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_3e.hex_6e.Thm_WassermanFaust_SignedGraph_isClusterable_iff
import Theorems.hex_17.hex_b0.Thm_WassermanFaust_SignedGraph_triangle

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

/-- In a complete signed graph, a clustering is forced: two distinct nodes are in the same
cluster exactly when the line between them is positive. -/
lemma clustering_complete (hS : S.graph = ⊤) {r : Setoid V} (hr : S.IsClustering r) (u v : V) :
    r u v ↔ (u = v ∨ S.negative s(u, v) = false) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun _ => Or.inl rfl, fun _ => r.refl u⟩
  · have := hr u v (by rw [hS]; exact huv)
    cases h : S.negative s(u, v) <;> simp_all

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (hS : S.graph = ⊤) :
    List.TFAE [S.IsClusterable, ∃! r : Setoid V, S.IsClustering r,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 → S.negCount c ≠ 1] := by
  tfae_have 1 ↔ 3 := isClusterable_iff
  tfae_have 3 → 4 := fun h u c hc _ => h u c hc
  tfae_have 2 → 1 := fun ⟨r, hr, _⟩ => ⟨r, hr⟩
  tfae_have 1 → 2 := by
    rintro ⟨r, hr⟩
    refine ⟨r, hr, fun r' hr' => ?_⟩
    ext u v
    rw [clustering_complete hS hr', clustering_complete hS hr]
  tfae_have 4 → 1 := by
    intro h4
    -- the only candidate: same cluster iff equal or joined by a positive line
    have htrans : ∀ u v w, (u = v ∨ S.negative s(u, v) = false) →
        (v = w ∨ S.negative s(v, w) = false) → (u = w ∨ S.negative s(u, w) = false) := by
      intro u v w h1 h2
      rcases h1 with rfl | h1
      · exact h2
      rcases h2 with rfl | h2
      · exact Or.inr h1
      by_cases huw : u = w
      · exact Or.inl huw
      right
      by_contra hn
      have hn' : S.negative s(u, w) = true := by simpa using hn
      have huv : u ≠ v := by rintro rfl; simp_all
      have hvw : v ≠ w := by rintro rfl; simp_all
      obtain ⟨c, hc, hl, -, hcount⟩ := triangle huv hvw huw hS
      apply h4 u c hc hl
      rw [hcount, Sym2.eq_swap (a := w), h1, h2, hn']
      rfl
    refine ⟨⟨fun u v => u = v ∨ S.negative s(u, v) = false,
      ⟨fun _ => Or.inl rfl, fun {u v} h => ?_, fun {u v w} => htrans u v w⟩⟩, fun u v huv => ?_⟩
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rwa [Sym2.eq_swap])
    · have : u ≠ v := huv.ne
      cases h : S.negative s(u, v) <;> simp_all
  tfae_finish
