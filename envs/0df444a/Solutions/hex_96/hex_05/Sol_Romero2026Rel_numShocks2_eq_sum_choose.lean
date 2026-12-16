-- Prove2me | solution 1 for Romero2026Rel.numShocks2_eq_sum_choose
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:25:38.460219+00:00
-- url     : https://prove2.me/submissions/c74e744c-5462-4f70-af3c-44503c502794

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    numShocks2 G = ∑ v, (deg G v).choose 2 := by
  classical
  have mi : ∀ v e, e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := fun v e => by
    rw [SimpleGraph.mem_incidenceFinset]; rfl
  have hdeg : ∀ v, deg G v = (G.incidenceFinset v).card := by
    intro v
    rw [G.card_incidenceFinset_eq_degree, ← G.card_neighborSet_eq_degree, deg, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hset : shocks2 G = Finset.univ.biUnion (fun v => (G.incidenceFinset v).powersetCard 2) := by
    ext S
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
      refine ⟨v, ?_, Finset.card_pair hef⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mi]
      rcases hx with rfl | rfl
      · exact ⟨he, hve⟩
      · exact ⟨hf, hvf⟩
    · rintro ⟨v, hsub, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
      have hx := (mi _ _).1 (hsub (Finset.mem_insert_self x {y}))
      have hy := (mi _ _).1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      exact ⟨x, y, hx.1, hy.1, hxy, ⟨v, hx.2, hy.2⟩, rfl⟩
  unfold numShocks2
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, hdeg]
  · intro v _ w _ hvw
    refine Finset.disjoint_left.2 fun S h1 h2 => ?_
    rw [Finset.mem_powersetCard] at h1 h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h1.2
    have hx1 := (mi _ _).1 (h1.1 (Finset.mem_insert_self x {y}))
    have hy1 := (mi _ _).1 (h1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    have hx2 := (mi _ _).1 (h2.1 (Finset.mem_insert_self x {y}))
    have hy2 := (mi _ _).1 (h2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    have ex := (Sym2.mem_and_mem_iff hvw).1 ⟨hx1.2, hx2.2⟩
    have ey := (Sym2.mem_and_mem_iff hvw).1 ⟨hy1.2, hy2.2⟩
    exact hxy (ex.trans ey.symm)

end Romero2026Rel

