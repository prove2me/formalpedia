-- Prove2me | solution 1 for DecrNearAddAPSP.W2.lemma_6_4
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:14:34.632098+00:00
-- url     : https://prove2.me/submissions/03ec5276-a7dd-49c3-8400-db3be49028e3

import Mathlib
import Definitions.hex_55.hex_5b.Def_DecrNearAddAPSP_W2_Graphs

open DecrNearAddAPSP.W2

namespace CE64

/-- The path `0 — 1 — 2` with unit weights. -/
def P3adj : SimpleGraph (Fin 3) where
  Adj a b := a.val + b.val = 1 ∨ a.val + b.val = 3
  symm := ⟨fun a b h => by omega⟩
  loopless := ⟨fun a h => by omega⟩

instance : DecidableRel P3adj.Adj := fun a b => by unfold P3adj; infer_instance

def G : WGraph (Fin 3) := ⟨P3adj, fun _ => 1⟩

lemma walkWeight_one {H : WGraph (Fin 3)} (hw : H.wt = fun _ => 1) {a b : Fin 3}
    (p : H.adj.Walk a b) : H.walkWeight p = p.length := by
  unfold WGraph.walkWeight
  rw [hw, ← SimpleGraph.Walk.length_edges]
  induction p.edges with
  | nil => simp
  | cons e l ih => simp [ih]; ring

lemma one_le_dist (a b : Fin 3) (hab : a ≠ b) : 1 ≤ G.dist a b := by
  unfold WGraph.dist
  refine le_iInf fun p => ?_
  rw [walkWeight_one rfl]
  have : p.length ≠ 0 := fun h => hab (SimpleGraph.Walk.eq_of_length_eq_zero h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

lemma dist_self (H : WGraph (Fin 3)) (a : Fin 3) : H.dist a a = 0 :=
  le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) bot_le

lemma dist_le_one {H : WGraph (Fin 3)} (hw : H.wt = fun _ => 1) {a b : Fin 3}
    (h : H.adj.Adj a b) : H.dist a b ≤ 1 := by
  refine iInf_le_of_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) ?_
  rw [walkWeight_one hw]; simp

lemma distTo_single (H : WGraph (Fin 3)) (a b : Fin 3) : H.distTo a {b} = H.dist a b := by
  simp [WGraph.distTo]

def H : WGraph (Fin 3) := G.restrict (G.hierEdges {2} ∪ G.incident 0)

lemma H_wt : H.wt = fun _ => 1 := rfl

lemma H_adj_10 : H.adj.Adj 1 0 := by
  simp only [H, WGraph.restrict, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨Or.inr ⟨by simp [G, P3adj], by simp⟩, by simp [G, P3adj]⟩, by decide⟩

lemma G_dist_12 : G.dist 1 2 ≤ 1 := dist_le_one rfl (by simp [G, P3adj])

lemma H_not_adj_2 (y : Fin 3) : ¬ H.adj.Adj 2 y := by
  simp only [H, WGraph.restrict, SimpleGraph.fromEdgeSet_adj, Set.mem_inter_iff,
    Set.mem_union, SimpleGraph.mem_edgeSet]
  rintro ⟨⟨hmem, hG⟩, -⟩
  have hy : y = 1 := by
    simp only [G, P3adj] at hG; fin_cases y <;> simp_all
  subst hy
  rcases hmem with hh | hi
  · simp only [WGraph.hierEdges, Set.mem_iUnion, WGraph.hierEdgesAt, Set.mem_setOf_eq] at hh
    obtain ⟨a, b, he, hab, hlt⟩ := hh
    rw [distTo_single] at hlt
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dist_self] at hlt; exact absurd hlt (by simp)
    · have := G_dist_12
      simp only [G, Nat.cast_one] at hlt this
      exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
  · simp [WGraph.incident] at hi

lemma H_dist_12 : H.dist 1 2 = ⊤ := by
  unfold WGraph.dist
  refine le_antisymm le_top (le_iInf fun p => ?_)
  exfalso
  cases h : p.reverse with
  | cons hadj _ => exact H_not_adj_2 _ hadj

end CE64

open CE64 in
theorem solution : ¬ (∀ {n : ℕ} (G : WGraph (Fin n)) (Si Si1 : Finset (Fin n)),
    G.PosWeights → Si1 ⊆ Si → ∀ (u v : Fin n), u ∈ Si → v ∈ G.cluster Si1 u →
    (G.dist u v = (G.restrict (G.hierEdges Si1 ∪ G.incident u)).dist u v ∧
    (G.restrict (G.hierEdges Si1 ∪ G.incident u)).cluster Si1 u = G.cluster Si1 u)) := by
  intro hall
  have hpos : CE64.G.PosWeights := fun _ _ => le_refl _
  have hv : (0 : Fin 3) ∈ CE64.G.cluster {2} 0 := by
    show CE64.G.dist 0 0 < CE64.G.distTo 0 {2}
    rw [dist_self, distTo_single]
    exact lt_of_lt_of_le (by norm_num) (one_le_dist 0 2 (by decide))
  have h := (hall CE64.G {0, 2} {2} hpos (by simp) 0 0 (by simp) hv).2
  have h1 : (1 : Fin 3) ∈ CE64.H.cluster {2} 0 := by
    show CE64.H.dist 1 0 < CE64.H.distTo 1 {2}
    rw [distTo_single, H_dist_12]
    exact lt_of_le_of_lt (dist_le_one H_wt H_adj_10) (by decide)
  change CE64.H.cluster {2} 0 = _ at h
  rw [h] at h1
  have h2 : CE64.G.dist 1 0 < CE64.G.distTo 1 {2} := h1
  rw [distTo_single] at h2
  have := one_le_dist 1 0 (by decide)
  have := G_dist_12
  exact absurd (lt_of_lt_of_le h2 (G_dist_12.trans (one_le_dist 1 0 (by decide))))
    (lt_irrefl _)
