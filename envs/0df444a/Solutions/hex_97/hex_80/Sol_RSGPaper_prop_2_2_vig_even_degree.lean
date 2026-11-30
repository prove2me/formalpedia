-- Prove2me | solution 1 for RSGPaper.prop_2_2_vig_even_degree
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T00:47:03.181406+00:00
-- url     : https://prove2.me/submissions/9bc47fe2-74c6-45c4-9255-9df25acc94cc

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Type

open RSGRecognition
set_option autoImplicit false

namespace RSGPaper.Prop22

open SimpleGraph

section Aux

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- On a trail, the number of edges at `z` equals the number of neighbours `y` of `z`
for which `zy` is used. -/
lemma countP_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (p : G.Walk a b) (hp : p.IsTrail) (z : V) :
    p.edges.countP (fun e => z ∈ e) =
      ((G.neighborFinset z).filter (fun y => s(z, y) ∈ p.edges)).card := by
  have hinj : Function.Injective (fun y : V => s(z, y)) := fun y y' h => Sym2.congr_right.mp h
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _),
    ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_filter, mem_neighborFinset]
  constructor
  · rintro ⟨he, hz⟩
    refine ⟨Sym2.Mem.other hz, ⟨?_, ?_⟩, Sym2.other_spec hz⟩
    · have h := p.edges_subset_edgeSet he
      rw [← Sym2.other_spec hz] at h
      exact h
    · rw [Sym2.other_spec hz]; exact he
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩
    exact ⟨hy, Sym2.mem_mk_left z y⟩

/-- In a graph with all degrees even, a trail from `w` that cannot be extended at its end
returns to `w`. -/
lemma end_eq_of_maximal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, Even (G.degree u)) {w z : V} (p : G.Walk w z) (hp : p.IsTrail)
    (hmax : ∀ y, G.Adj z y → s(z, y) ∈ p.edges) : z = w := by
  by_contra hne
  have hodd : ¬ Even (p.edges.countP fun e => z ∈ e) := by
    rw [hp.even_countP_edges_iff]
    intro h
    exact (h (Ne.symm hne)).2 rfl
  apply hodd
  rw [countP_eq_card_filter G p hp,
    Finset.filter_true_of_mem (fun y hy => hmax y ((mem_neighborFinset _ _ _).mp hy)),
    card_neighborFinset_eq_degree]
  exact hdeg z

lemma isTrail_concat {G : SimpleGraph V} {w z y : V} (p : G.Walk w z) (hp : p.IsTrail)
    (h : G.Adj z y) (hnot : s(z, y) ∉ p.edges) : (p.concat h).IsTrail := by
  rw [Walk.isTrail_def, Walk.edges_concat, List.concat_eq_append, List.nodup_append]
  refine ⟨hp.edges_nodup, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  rintro rfl
  exact hnot ha

/-- In a graph with all degrees even, every vertex with a neighbour lies on a nonempty
closed trail. -/
lemma exists_closed_trail (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, Even (G.degree u)) {w y : V} (h : G.Adj w y) :
    ∃ c : G.Walk w w, c.IsTrail ∧ 0 < c.length := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ (z : V) (p : G.Walk w z), p.IsTrail ∧ 0 < p.length ∧ n ≤ p.length := by
    intro n
    induction n with
    | zero => exact ⟨y, .cons h .nil, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨z, p, hp, hpos, hn⟩ := ih
      by_cases hmax : ∀ y', G.Adj z y' → s(z, y') ∈ p.edges
      · have hz := end_eq_of_maximal G hdeg p hp hmax
        subst hz
        exact absurd hpos (not_lt.mpr (hcon p hp))
      · push Not at hmax
        obtain ⟨y', hadj, hnot⟩ := hmax
        refine ⟨y', p.concat hadj, isTrail_concat p hp hadj hnot, ?_, ?_⟩ <;>
          simp [Walk.length_concat] <;> omega
  obtain ⟨z, p, hp, -, hn⟩ := key (G.edgeFinset.card + 1)
  have := hp.length_le_card_edgeFinset
  omega

/-- Along any walk starting on the support of `T` that uses an edge outside `T`, some
vertex of `T` has an incident edge outside `T`. -/
lemma exists_unused_on_support (G : SimpleGraph V) {v : V} (T : G.Walk v v) :
    ∀ {a b : V} (q : G.Walk a b), a ∈ T.support → (∃ e ∈ q.edges, e ∉ T.edges) →
      ∃ w ∈ T.support, ∃ y, G.Adj w y ∧ s(w, y) ∉ T.edges := by
  intro a b q
  induction q with
  | nil => rintro - ⟨e, he, -⟩; simp at he
  | @cons a c b hac q ih =>
    rintro ha ⟨e, he, hne⟩
    by_cases hT : s(a, c) ∈ T.edges
    · apply ih (T.snd_mem_support_of_mem_edges hT)
      refine ⟨e, ?_, hne⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd hT hne
      · exact he
    · exact ⟨a, ha, c, hac, hT⟩

/-- A closed trail at `v` with an unused edge at one of its vertices can be lengthened. -/
lemma extend (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, Even (G.degree u))
    {v : V} (T : G.Walk v v) (hT : T.IsTrail) {w y : V} (hw : w ∈ T.support)
    (hadj : G.Adj w y) (hnot : s(w, y) ∉ T.edges) :
    ∃ T' : G.Walk v v, T'.IsTrail ∧ T.length < T'.length := by
  classical
  set H := G.deleteEdges {e | e ∈ T.edges} with hHdef
  -- Degrees stay even after deleting the edges of a closed trail.
  have hdegH : ∀ u, Even (H.degree u) := by
    intro u
    have hnb : H.neighborFinset u = (G.neighborFinset u).filter (fun y => s(u, y) ∉ T.edges) := by
      ext y
      simp [H, mem_neighborFinset, deleteEdges_adj]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset u) (fun y => s(u, y) ∈ T.edges)
    have hT_even : Even (T.edges.countP fun e => u ∈ e) :=
      (hT.even_countP_edges_iff u).mpr (fun h => absurd rfl h)
    rw [countP_eq_card_filter G T hT] at hT_even
    rw [← card_neighborFinset_eq_degree, hnb]
    have hG := hdeg u
    rw [← card_neighborFinset_eq_degree, ← hsplit] at hG
    exact (Nat.even_add.mp hG).mp hT_even
  have hadjH : H.Adj w y := by
    rw [hHdef, deleteEdges_adj]
    exact ⟨hadj, hnot⟩
  obtain ⟨C, hC, hCpos⟩ := exists_closed_trail H hdegH hadjH
  have hCnot : ∀ e ∈ C.edges, e ∉ T.edges := by
    intro e he heT
    have h := C.edges_subset_edgeSet he
    rw [hHdef, edgeSet_deleteEdges] at h
    exact h.2 heT
  let C' : G.Walk w w := C.mapLe (deleteEdges_le _)
  have hC' : C'.IsTrail := (Walk.isTrail_mapLe _).mpr hC
  have hC'edges : C'.edges = C.edges := Walk.edges_mapLe_eq_edges _ _
  let A := T.takeUntil w hw
  let B := T.dropUntil w hw
  have hspec : A.append B = T := T.take_spec hw
  have hTAB : (A.append B).IsTrail := hspec ▸ hT
  rw [Walk.isTrail_append] at hTAB
  obtain ⟨hA, hB, hAB⟩ := hTAB
  have hAsub : ∀ e ∈ A.edges, e ∈ T.edges := fun e he =>
    hspec ▸ (by rw [Walk.edges_append]; exact List.mem_append_left _ he)
  have hBsub : ∀ e ∈ B.edges, e ∈ T.edges := fun e he =>
    hspec ▸ (by rw [Walk.edges_append]; exact List.mem_append_right _ he)
  refine ⟨A.append (C'.append B), ?_, ?_⟩
  · rw [Walk.isTrail_append, Walk.isTrail_append, Walk.edges_append, hC'edges]
    refine ⟨hA, ⟨hC', hB, ?_⟩, ?_⟩
    · intro e heC heB
      exact hCnot e heC (hBsub e heB)
    · rw [List.disjoint_append_right]
      refine ⟨?_, hAB⟩
      intro e heA heC
      exact hCnot e heC (hAsub e heA)
  · have hlen : T.length = A.length + B.length := by rw [← hspec, Walk.length_append]
    simp only [Walk.length_append, C', Walk.length_mapLe]
    omega

end Aux


theorem exists_closed_trail_of_even_degree {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : ∀ u : V, Even (G.neighborSet u).ncard) :
    ∀ v : V, ∃ p : G.Walk v v, p.IsTrail ∧
      ∀ x y : V, G.Adj x y → G.Reachable v x → s(x, y) ∈ p.edges := by
  classical
  cases nonempty_fintype V
  have hdeg : ∀ u, Even (G.degree u) := by
    intro u
    have := hG u
    rwa [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree] at this
  intro v
  by_contra hno
  push Not at hno
  have key : ∀ n : ℕ, ∃ T : G.Walk v v, T.IsTrail ∧ n ≤ T.length := by
    intro n
    induction n with
    | zero => exact ⟨.nil, by simp, le_rfl⟩
    | succ n ih =>
      obtain ⟨T, hT, hn⟩ := ih
      obtain ⟨x, y, hxy, ⟨q⟩, hnot⟩ := hno T hT
      obtain ⟨w, hw, y', hadj, hnot'⟩ :=
        exists_unused_on_support G T (q.concat hxy) T.start_mem_support
          ⟨s(x, y), by simp [Walk.edges_concat], hnot⟩
      obtain ⟨T', hT', hlen⟩ := extend G hdeg T hT hw hadj hnot'
      exact ⟨T', hT', by omega⟩
  obtain ⟨T, hT, hn⟩ := key (G.edgeFinset.card + 1)
  have := hT.length_le_card_edgeFinset
  omega

/-- A vertex witness permutes `N(u)` as a fixed-point-free involution, so `|N(u)|` is even. -/
lemma even_degree_of_vertex_witness {V : Type} [Finite V] (G : SimpleGraph V) {u : V}
    {f : GraphAut G} (hf : ValidAt G (.inl u) f) : Even (G.neighborSet u).ncard := by
  classical
  cases nonempty_fintype V
  obtain ⟨hff, -, hfu, hmove⟩ := hf
  have hN : ∀ x, x ∈ G.neighborSet u ↔ f.val x ∈ G.neighborSet u := by
    intro x
    simp only [mem_neighborSet]
    conv_rhs => rw [← hfu]
    exact (f.property u x).symm
  let σ : Equiv.Perm (G.neighborSet u) := f.val.subtypePerm (fun x => (hN x).symm)
  have hσ2 : σ ^ 2 = 1 := by
    ext ⟨x, hx⟩
    have h := congrArg (fun g : GraphAut G => g.val x) hff
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq] at h
    simp only [pow_two, Equiv.Perm.mul_apply, σ, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply]
    exact h
  have hsupp : σ.support = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, ne_eq]
    intro h
    exact hmove x hx (congrArg Subtype.val h)
  have h2 := Equiv.Perm.two_dvd_card_support hσ2
  rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h2
  exact even_iff_two_dvd.mpr h2

end RSGPaper.Prop22

open RSGPaper RSGPaper.Prop22 SimpleGraph in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (hG : IsVIG G) :
    (∀ u : V, Even (G.neighborSet u).ncard) ∧
    (∀ v : V, ∃ p : G.Walk v v, p.IsTrail ∧
      ∀ x y : V, G.Adj x y → G.Reachable v x → s(x, y) ∈ p.edges) ∧
    (∀ x y : V, G.Adj x y → ¬ G.IsBridge s(x, y)) := by
  have heven : ∀ u : V, Even (G.neighborSet u).ncard := fun u =>
    let ⟨_, hf⟩ := hG u
    even_degree_of_vertex_witness G hf
  have heuler := exists_closed_trail_of_even_degree G heven
  refine ⟨heven, heuler, ?_⟩
  intro x y hxy hbridge
  obtain ⟨p, hp, hcov⟩ := heuler x
  have he : s(x, y) ∈ p.edges := hcov x y hxy (Reachable.refl x)
  have h2 := hp.isEdgeReachable_two (p.fst_mem_support_of_mem_edges he)
    (p.snd_mem_support_of_mem_edges he)
  exact ((isBridge_iff_not_isEdgeReachable_two hxy).mp hbridge) h2
