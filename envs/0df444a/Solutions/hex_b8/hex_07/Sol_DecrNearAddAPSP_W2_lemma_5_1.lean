-- Prove2me | solution 1 for DecrNearAddAPSP.W2.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:10:29.962682+00:00
-- url     : https://prove2.me/submissions/63dd8708-dbad-4e59-b497-6fb2cf99a3cc

import Mathlib
import Definitions.hex_55.hex_5b.Def_DecrNearAddAPSP_W2_Graphs

set_option autoImplicit false

namespace DecrNearAddAPSP.W2

namespace WGraph

variable {α : Type} (G : WGraph α)

lemma ww_cons {u v w : α} (h : G.adj.Adj u v) (p : G.adj.Walk v w) :
    G.walkWeight (SimpleGraph.Walk.cons h p) = G.wt s(u, v) + G.walkWeight p := by
  simp [walkWeight]

lemma ww_nil {u : α} : G.walkWeight (SimpleGraph.Walk.nil : G.adj.Walk u u) = 0 := by
  simp [walkWeight]

lemma ww_append {u v w : α} (p : G.adj.Walk u v) (q : G.adj.Walk v w) :
    G.walkWeight (p.append q) = G.walkWeight p + G.walkWeight q := by
  simp [walkWeight, SimpleGraph.Walk.edges_append]

lemma dist_le_ww {u v : α} (p : G.adj.Walk u v) : G.dist u v ≤ G.walkWeight p :=
  iInf_le (fun p : G.adj.Walk u v => (G.walkWeight p : ℕ∞)) p

lemma dist_attained {u v : α} (h : G.dist u v ≠ ⊤) :
    ∃ p : G.adj.Walk u v, (G.walkWeight p : ℕ∞) = G.dist u v := by
  have hne : Nonempty (G.adj.Walk u v) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact h (by simp [dist])
  exact ENat.exists_eq_iInf _

lemma dist_self_le (u : α) : G.dist u u ≤ ((0 : ℕ) : ℕ∞) := by
  have := G.dist_le_ww (SimpleGraph.Walk.nil : G.adj.Walk u u)
  rwa [ww_nil] at this

lemma dist_edge_le {x y : α} (h : G.adj.Adj x y) : G.dist x y ≤ (G.wt s(x, y) : ℕ∞) := by
  have := G.dist_le_ww (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  rwa [ww_cons, ww_nil, add_zero] at this

lemma dist_tri (u x s : α) : G.dist u s ≤ G.dist u x + G.dist x s := by
  by_cases h1 : G.dist u x = ⊤
  · simp [h1]
  by_cases h2 : G.dist x s = ⊤
  · simp [h2]
  obtain ⟨p, hp⟩ := G.dist_attained h1
  obtain ⟨q, hq⟩ := G.dist_attained h2
  rw [← hp, ← hq, ← Nat.cast_add, ← ww_append]
  exact G.dist_le_ww _

/-- A single edge `x y` whose prefix bound stays strictly below `δ(u, S)` lies in `E_S(x)`. -/
lemma step (S : Finset α) {u x y : α} (A : ℕ) (hA : G.dist u x ≤ A) (h : G.adj.Adj x y)
    (hlt : ((A + G.wt s(x, y) : ℕ) : ℕ∞) < G.distTo u S) : s(x, y) ∈ G.hierEdges S := by
  refine Set.mem_iUnion.2 ⟨x, y, rfl, h, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have h1 : G.distTo x S < ((G.wt s(x, y) + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hc (by exact_mod_cast Nat.lt_succ_self _)
  unfold distTo at h1
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 h1
  obtain ⟨hsS, hs'⟩ := iInf_lt_iff.1 hs
  have hxs : G.dist x s ≤ (G.wt s(x, y) : ℕ∞) := by
    by_contra hc'
    rw [not_le] at hc'
    have : ((G.wt s(x, y) + 1 : ℕ) : ℕ∞) ≤ G.dist x s := by
      push_cast; exact Order.add_one_le_of_lt hc'
    exact absurd hs' (not_lt.2 this)
  have hD : G.distTo u S ≤ G.dist u s := iInf₂_le s hsS
  have : G.dist u s ≤ ((A + G.wt s(x, y) : ℕ) : ℕ∞) := by
    calc G.dist u s ≤ G.dist u x + G.dist x s := G.dist_tri u x s
      _ ≤ (A : ℕ∞) + (G.wt s(x, y) : ℕ∞) := add_le_add hA hxs
      _ = ((A + G.wt s(x, y) : ℕ) : ℕ∞) := by push_cast; rfl
  exact absurd hlt (not_lt.2 (hD.trans this))

lemma key1 (S : Finset α) (u : α) {x v : α} (q : G.adj.Walk x v) :
    ∀ A : ℕ, G.dist u x ≤ A → ((A + G.walkWeight q : ℕ) : ℕ∞) < G.distTo u S →
      ∀ e ∈ q.edges, e ∈ G.hierEdges S := by
  induction q with
  | nil => intro A _ _ e he; simp at he
  | @cons x y v h r ih =>
    intro A hA hlt e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    have hw := G.ww_cons h r
    rcases he with rfl | he
    · apply G.step S A hA h
      refine lt_of_le_of_lt ?_ hlt
      exact_mod_cast (by omega : A + G.wt s(x, y) ≤ A + G.walkWeight (SimpleGraph.Walk.cons h r))
    · refine ih (A + G.wt s(x, y)) ?_ ?_ e he
      · calc G.dist u y ≤ G.dist u x + G.dist x y := G.dist_tri u x y
          _ ≤ (A : ℕ∞) + (G.wt s(x, y) : ℕ∞) := add_le_add hA (G.dist_edge_le h)
          _ = ((A + G.wt s(x, y) : ℕ) : ℕ∞) := by push_cast; rfl
      · have : A + G.wt s(x, y) + G.walkWeight r = A + G.walkWeight (SimpleGraph.Walk.cons h r) := by
          omega
        rw [this]; exact hlt

lemma key2 (hpos : G.PosWeights) (S : Finset α) (u : α) {x v : α} (q : G.adj.Walk x v) :
    ∀ A : ℕ, G.dist u x ≤ A → ((A + G.walkWeight q : ℕ) : ℕ∞) ≤ G.distTo u S →
      ∀ e ∈ q.edges, e ∈ G.hierEdges S ∪ G.incident v := by
  induction q with
  | nil => intro A _ _ e he; simp at he
  | @cons x y v h r ih =>
    intro A hA hle e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    have hw := G.ww_cons h r
    cases r with
    | nil =>
      rcases he with rfl | he
      · exact Or.inr ⟨G.adj.mem_edgeSet.2 h, Sym2.mem_mk_right x _⟩
      · simp at he
    | @cons _ z _ h' r' =>
      have hw' := G.ww_cons h' r'
      have hp1 : 1 ≤ G.wt s(y, z) := hpos _ (G.adj.mem_edgeSet.2 h')
      rcases he with rfl | he
      · refine Or.inl (G.step S A hA h ?_)
        refine lt_of_lt_of_le ?_ hle
        exact_mod_cast (by omega :
          A + G.wt s(x, y) < A + G.walkWeight (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h' r')))
      · refine ih (A + G.wt s(x, y)) ?_ ?_ e he
        · calc G.dist u y ≤ G.dist u x + G.dist x y := G.dist_tri u x y
            _ ≤ (A : ℕ∞) + (G.wt s(x, y) : ℕ∞) := add_le_add hA (G.dist_edge_le h)
            _ = ((A + G.wt s(x, y) : ℕ) : ℕ∞) := by push_cast; rfl
        · have : A + G.wt s(x, y) + G.walkWeight (SimpleGraph.Walk.cons h' r') =
              A + G.walkWeight (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h' r')) := by
            omega
          rw [this]; exact hle

lemma dist_restrict_le_of (F : Set (Sym2 α)) {u v : α} (q : G.adj.Walk u v)
    (hq : ∀ e ∈ q.edges, e ∈ F) : (G.restrict F).dist u v ≤ G.walkWeight q := by
  have hq' : ∀ e ∈ q.edges, e ∈ (G.restrict F).adj.edgeSet := by
    intro e he
    simp only [restrict, SimpleGraph.edgeSet_fromEdgeSet]
    have hE := q.edges_subset_edgeSet he
    exact ⟨⟨hq e he, hE⟩, G.adj.not_isDiag_of_mem_edgeSet hE⟩
  have := (G.restrict F).dist_le_ww (q.transfer (G.restrict F).adj hq')
  have hw : (G.restrict F).walkWeight (q.transfer (G.restrict F).adj hq') = G.walkWeight q := by
    unfold walkWeight; rw [SimpleGraph.Walk.edges_transfer]; rfl
  rwa [hw] at this

lemma dist_le_restrict (F : Set (Sym2 α)) (u v : α) : G.dist u v ≤ (G.restrict F).dist u v := by
  refine le_iInf fun p => ?_
  have hp : ∀ e ∈ p.edges, e ∈ G.adj.edgeSet := fun e he => by
    have := p.edges_subset_edgeSet he
    simp only [restrict, SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1.2
  have := G.dist_le_ww (p.transfer G.adj hp)
  have hw : G.walkWeight (p.transfer G.adj hp) = (G.restrict F).walkWeight p := by
    unfold walkWeight; rw [SimpleGraph.Walk.edges_transfer]; rfl
  rwa [hw] at this

end WGraph

end DecrNearAddAPSP.W2

open DecrNearAddAPSP.W2 in
theorem solution {n : ℕ} (G : WGraph (Fin n)) (S : Finset (Fin n)) (u p : Fin n)
    (hpos : G.PosWeights) (hp : G.IsPivot S u p) :
    (∀ v : Fin n, G.dist u v < G.dist u p →
      (G.restrict (G.hierEdges S)).dist u v = G.dist u v) ∧
    (G.restrict (G.hierEdges S ∪ G.incident p)).dist u p = G.dist u p := by
  have hD : G.distTo u S = G.dist u p :=
    le_antisymm (iInf₂_le p hp.1) (le_iInf₂ fun s hs => hp.2 s hs)
  refine ⟨fun v hv => ?_, ?_⟩
  · refine le_antisymm ?_ (G.dist_le_restrict _ u v)
    obtain ⟨q, hq⟩ := G.dist_attained (ne_top_of_lt hv)
    rw [← hq]
    refine G.dist_restrict_le_of _ q (G.key1 S u q 0 (G.dist_self_le u) ?_)
    rw [hD, zero_add, hq]; exact hv
  · refine le_antisymm ?_ (G.dist_le_restrict _ u p)
    by_cases htop : G.dist u p = ⊤
    · rw [htop]; exact le_top
    obtain ⟨q, hq⟩ := G.dist_attained htop
    rw [← hq]
    refine G.dist_restrict_le_of _ q (G.key2 hpos S u q 0 (G.dist_self_le u) ?_)
    rw [hD, zero_add, hq]

#print axioms solution
