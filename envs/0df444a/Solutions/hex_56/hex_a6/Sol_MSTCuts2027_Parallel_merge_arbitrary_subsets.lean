-- Prove2me | solution 1 for MSTCuts2027.Parallel.merge_arbitrary_subsets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:49:34.309339+00:00
-- url     : https://prove2.me/submissions/3d1274fe-f9da-40dd-958a-4ffbe43059be

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_31.hex_d2.Thm_FlowsNetworks_MultiTerminal_maximal_spanning_subtree_iff
import Theorems.hex_f3.hex_c9.Thm_MSTCuts2027_Parallel_Impl_prune_edges_spec
import Theorems.hex_c9.hex_63.Thm_MSTCuts2027_Parallel_Impl_tree_root_proxy

open MSTCuts2027.Parallel FlowsNetworks.MultiTerminal

namespace MergeThm2

theorem walk_cross_mem {α : Type} {G : SimpleGraph α} (R : α → Prop) :
    ∀ {a b : α} (q : G.Walk a b), R a → ¬ R b → ∃ c d, s(c, d) ∈ q.edges ∧ R c ∧ ¬ R d := by
  intro a b q
  induction q with
  | nil => intro h h'; exact absurd h h'
  | @cons a c b h _ ih =>
    intro ha hb
    by_cases hc : R c
    · obtain ⟨x, y, hx, h1, h2⟩ := ih hc hb
      exact ⟨x, y, by simp [hx], h1, h2⟩
    · exact ⟨a, c, by simp, ha, hc⟩

theorem bottleneck_transfer {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : SimpleGraph α) (a : Sym2 α → ℝ)
    (hbot : ∀ u v : α, u ≠ v → ∃ q : H.Walk u v, ∀ e ∈ q.edges, a s(u, v) ≤ a e) :
    (∃ T, IsMaximalSpanningSubtree H T a) ∧
      ∀ T, IsMaximalSpanningSubtree H T a → IsMaximalSpanningSubtree ⊤ T a := by
  classical
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · obtain ⟨q, -⟩ := hbot u v h; exact ⟨q⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨T0, hT0le, hT0⟩ := hconn.exists_isTree_le
    obtain ⟨T, hT, hTmax⟩ := Set.exists_max_image {T : SimpleGraph α | IsSpanningSubtree H T}
      (length a) (Set.toFinite _) ⟨T0, hT0le, hT0⟩
    exact ⟨T, hT, fun T' h' => hTmax T' h'⟩
  · intro T hT
    have hout := (maximal_spanning_subtree_iff H T hconn a hT.1).1 hT
    have hTs : IsSpanningSubtree ⊤ T := ⟨le_top, hT.1.2⟩
    refine (maximal_spanning_subtree_iff ⊤ T SimpleGraph.connected_top a hTs).2 ?_
    intro x y hxy hnT p hp f hf
    induction f using Sym2.ind with
    | h c0 d0 =>
    have hTf : T.Adj c0 d0 := p.edges_subset_edgeSet hf
    have hxy' : ¬ (T.deleteEdges {s(c0, d0)}).Reachable x y := by
      rintro ⟨r⟩
      let r' : T.Walk x y := r.mapLe (SimpleGraph.deleteEdges_le _)
      have huniq := hT.1.2.isAcyclic.path_unique ⟨p, hp⟩ ⟨r'.bypass, r'.bypass_isPath⟩
      have hpe : p = r'.bypass := congrArg Subtype.val huniq
      rw [hpe] at hf
      have h1 := r'.edges_bypass_subset_edges hf
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h1
      have h2 := r.edges_subset_edgeSet h1
      rw [SimpleGraph.edgeSet_deleteEdges] at h2
      exact h2.2 rfl
    obtain ⟨q, hq⟩ := hbot x y hxy
    obtain ⟨c, d, hcd, hc, hd⟩ := walk_cross_mem
      (fun z => (T.deleteEdges {s(c0, d0)}).Reachable x z) q (SimpleGraph.Reachable.refl x) hxy'
    have hle := hq _ hcd
    by_cases hg : s(c, d) = s(c0, d0)
    · rw [← hg]; exact hle
    have hHcd : H.Adj c d := q.edges_subset_edgeSet hcd
    have hnTcd : ¬ T.Adj c d := by
      intro h
      apply hd
      exact hc.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨h, by simpa using hg⟩))
    let P : T.Path c d := (hT.1.2.connected.preconnected c d).some.toPath
    have hfP : s(c0, d0) ∈ P.1.edges := by
      by_contra hn
      apply hd
      refine hc.trans ⟨P.1.toDeleteEdges {s(c0, d0)} ?_⟩
      intro g hg' hg''
      simp only [Set.mem_singleton_iff] at hg''
      subst hg''
      exact hn hg'
    exact hle.trans (hout c d hHcd hnTcd P.1 P.2 _ hfP)

theorem lam_triangle {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    {x u v : V} (hxu : x ≠ u) : min (lam F x v) (lam F u v) ≤ lam F x u := by
  obtain ⟨E, hE⟩ := exists_isMincut F hxu
  rw [lam_eq_of_isMincut F hE]
  have h1 := hE.1
  by_cases hs : Separates E x v
  · exact (min_le_left _ _).trans (lam_le_of_separates F hs)
  · have : Separates E u v := by unfold Separates at *; tauto
    exact (min_le_right _ _).trans (lam_le_of_separates F this)

theorem tree_bot {n : ℕ} (F : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (T : SimpleGraph {y // y ∈ S}) (h : IsMSTOn F S T) :
    ∀ u v : {y // y ∈ S}, u ≠ v →
      ∃ p : T.Walk u v, ∀ e ∈ p.edges, capacityOn F S s(u, v) ≤ capacityOn F S e := by
  classical
  intro u v huv
  have : Nonempty {y // y ∈ S} := ⟨u⟩
  by_cases hadj : T.Adj u v
  · exact ⟨.cons hadj .nil, by simp⟩
  · have hout := (maximal_spanning_subtree_iff ⊤ T SimpleGraph.connected_top _ h.1).1 h
    let p := (h.1.2.connected.preconnected u v).some.toPath
    exact ⟨p.1, fun e he => hout u v (by simpa using huv) hadj p.1 p.2 e he⟩

theorem map_bot {n : ℕ} (F : Finset (Fin n) → ℝ) {S W : Finset (Fin n)}
    (T : SimpleGraph {y // y ∈ S}) (hT : IsMSTOn F S T) (H : SimpleGraph {y // y ∈ W})
    (ι : T →g H) (hι : ∀ y, (ι y).1 = y.1) (u v : {y // y ∈ S}) (huv : u ≠ v)
    (x y : {y // y ∈ W}) (hx : ι u = x) (hy : ι v = y) :
    ∃ q : H.Walk x y, ∀ e ∈ q.edges, capacityOn F W s(x, y) ≤ capacityOn F W e := by
  subst hx hy
  obtain ⟨p, hp⟩ := tree_bot F S T hT u v huv
  refine ⟨p.map ι, fun e he => ?_⟩
  rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hc : ∀ e'' : Sym2 {y // y ∈ S}, capacityOn F W (Sym2.map ι e'') = capacityOn F S e'' := by
    intro e''
    induction e'' using Sym2.ind with
    | h a b =>
      show lam F (ι a).1 (ι b).1 = lam F a.1 b.1
      rw [hι, hι]
  rw [hc]
  have h0 : capacityOn F W s(ι u, ι v) = capacityOn F S s(u, v) := by
    show lam F (ι u).1 (ι v).1 = lam F u.1 v.1
    rw [hι, hι]
  rw [h0]
  exact hp e' he'

def inl1 {n : ℕ} {V1 V2 : Finset (Fin n)} (T1 : SimpleGraph {y // y ∈ V1})
    (T2 : SimpleGraph {y // y ∈ V2}) (P : Finset (Fin n × Fin n)) :
    T1 →g mergeGraph T1 T2 P where
  toFun y := ⟨y.1, Finset.mem_union_left _ y.2⟩
  map_rel' := by
    intro a b h
    exact ⟨fun he => T1.ne_of_adj h (Subtype.ext (Subtype.mk.inj he)), Or.inl ⟨a.2, b.2, h⟩⟩

def inl2 {n : ℕ} {V1 V2 : Finset (Fin n)} (T1 : SimpleGraph {y // y ∈ V1})
    (T2 : SimpleGraph {y // y ∈ V2}) (P : Finset (Fin n × Fin n)) :
    T2 →g mergeGraph T1 T2 P where
  toFun y := ⟨y.1, Finset.mem_union_right _ y.2⟩
  map_rel' := by
    intro a b h
    exact ⟨fun he => T2.ne_of_adj h (Subtype.ext (Subtype.mk.inj he)),
      Or.inr (Or.inl ⟨a.2, b.2, h⟩)⟩

theorem merge_mst {n : ℕ} (F : Finset (Fin n) → ℝ) (V1 V2 : Finset (Fin n)) (hd : Disjoint V1 V2)
    (T1 : SimpleGraph {y // y ∈ V1}) (T2 : SimpleGraph {y // y ∈ V2})
    (h1 : IsMSTOn F V1 T1) (h2 : IsMSTOn F V2 T2) (P : Finset (Fin n × Fin n))
    (hcross : ∀ u ∈ V1, ∀ v ∈ V2, (∃ a ∈ V2, (u, a) ∈ P ∧ lam F u v ≤ lam F u a) ∨
      (∃ b ∈ V1, (b, v) ∈ P ∧ lam F u v ≤ lam F b v)) :
    (∃ T, IsMaximalSpanningSubtree (mergeGraph T1 T2 P) T (capacityOn F (V1 ∪ V2))) ∧
      ∀ T, IsMaximalSpanningSubtree (mergeGraph T1 T2 P) T (capacityOn F (V1 ∪ V2)) →
        IsMSTOn F (V1 ∪ V2) T := by
  classical
  set H := mergeGraph T1 T2 P with hH
  obtain ⟨⟨z, hz⟩⟩ := h1.1.2.connected.nonempty
  have : Nonempty {y // y ∈ V1 ∪ V2} := ⟨⟨z, Finset.mem_union_left _ hz⟩⟩
  have hι1 : ∀ y, (inl1 T1 T2 P y).1 = y.1 := fun y => rfl
  have hι2 : ∀ y, (inl2 T1 T2 P y).1 = y.1 := fun y => rfl
  have hne : ∀ a b : Fin n, a ∈ V1 → b ∈ V2 → a ≠ b := by
    intro a b ha hb hab
    subst hab
    exact Finset.disjoint_left.1 hd ha hb
  have cross : ∀ x y : {y // y ∈ V1 ∪ V2}, x.1 ∈ V1 → y.1 ∈ V2 →
      ∃ q : H.Walk x y, ∀ e ∈ q.edges, capacityOn F (V1 ∪ V2) s(x, y) ≤ capacityOn F (V1 ∪ V2) e := by
    rintro ⟨x, hxW⟩ ⟨y, hyW⟩ hx hy
    simp only at hx hy
    have hcap : ∀ (a b : {y // y ∈ V1 ∪ V2}), capacityOn F (V1 ∪ V2) s(a, b) = lam F a.1 b.1 :=
      fun a b => rfl
    rcases hcross x hx y hy with ⟨a, ha, hP, hle⟩ | ⟨b, hb, hP, hle⟩
    · let wa : {y // y ∈ V1 ∪ V2} := ⟨a, Finset.mem_union_right _ ha⟩
      have hadj : H.Adj ⟨x, hxW⟩ wa :=
        ⟨fun he => hne x a hx ha (congrArg Subtype.val he), Or.inr (Or.inr (Or.inl hP))⟩
      by_cases hay : a = y
      · subst hay
        refine ⟨.cons hadj .nil, ?_⟩
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
        subst he; exact le_rfl
      · obtain ⟨q2, hq2⟩ := map_bot F T2 h2 H (inl2 T1 T2 P) hι2 ⟨a, ha⟩ ⟨y, hy⟩
          (fun he => hay (congrArg Subtype.val he)) wa ⟨y, hyW⟩ rfl rfl
        refine ⟨.cons hadj q2, ?_⟩
        have htri : lam F x y ≤ lam F a y := by
          have := lam_triangle F (x := a) (u := y) (v := x) hay
          refine le_trans (le_min ?_ ?_) this
          · rw [lam_comm F a x]; exact hle
          · rw [lam_comm]
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · rw [hcap, hcap]; exact hle
        · rw [hcap]
          have := hq2 e he
          rw [hcap] at this
          exact htri.trans this
    · let wb : {y // y ∈ V1 ∪ V2} := ⟨b, Finset.mem_union_left _ hb⟩
      have hadj : H.Adj wb ⟨y, hyW⟩ :=
        ⟨fun he => hne b y hb hy (congrArg Subtype.val he), Or.inr (Or.inr (Or.inl hP))⟩
      by_cases hbx : b = x
      · subst hbx
        refine ⟨.cons hadj .nil, ?_⟩
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
        subst he; exact le_rfl
      · obtain ⟨q1, hq1⟩ := map_bot F T1 h1 H (inl1 T1 T2 P) hι1 ⟨x, hx⟩ ⟨b, hb⟩
          (fun he => hbx (congrArg Subtype.val he).symm) ⟨x, hxW⟩ wb rfl rfl
        refine ⟨q1.append (.cons hadj .nil), ?_⟩
        have htri : lam F x y ≤ lam F x b := by
          have := lam_triangle F (x := x) (u := b) (v := y) (fun h => hbx h.symm)
          rw [min_eq_left hle] at this
          exact this
        intro e he
        rw [SimpleGraph.Walk.edges_append] at he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_append,
          List.mem_singleton] at he
        rcases he with he | rfl
        · rw [hcap]
          have := hq1 e he
          rw [hcap] at this
          exact htri.trans this
        · rw [hcap, hcap]; exact hle
  apply bottleneck_transfer H
  intro x y hxy
  rcases Finset.mem_union.1 x.2 with hx | hx <;> rcases Finset.mem_union.1 y.2 with hy | hy
  · exact map_bot F T1 h1 H (inl1 T1 T2 P) hι1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      (fun he => hxy (Subtype.ext (Subtype.mk.inj he))) x y rfl rfl
  · exact cross x y hx hy
  · obtain ⟨q, hq⟩ := cross y x hy hx
    refine ⟨q.reverse, fun e he => ?_⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    rw [Sym2.eq_swap]; exact hq e he
  · exact map_bot F T2 h2 H (inl2 T1 T2 P) hι2 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      (fun he => hxy (Subtype.ext (Subtype.mk.inj he))) x y rfl rfl

theorem side : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
    ∀ (Q : Oracle ℝ n) (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
    IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
    TableOK F σ LB.toFinset →
    ∃ o, Halts (machine Q) algorithms Prog.pPruneEdges
        [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
      o.work ≤ c * (LA.length * LB.length + 1) ∧
      ∀ x ∈ LA, ∃ a : Fin n, rootValue n o.store.mem x lb = ((a : ℕ) : ℤ) ∧
        IsProxyEdge F x LB.toFinset (storedCover σ LB.toFinset) a := by
  obtain ⟨c, hc⟩ := Impl.prune_edges_spec
  refine ⟨c, ?_⟩
  intro n F hF Q σ la lb LA LB hR hne hOA hOB hD hTab
  have hptr : ∀ u ∈ LB, ∀ v ∈ LB, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n := by
    intro u hu v hv huv
    obtain ⟨p, h1, h2, h3, -⟩ := hTab u (by simpa using hu) v (by simpa using hv) huv
    exact ⟨p, h1, h2, h3⟩
  obtain ⟨o, hH, htree, hwr, -, hwork, -⟩ := hc n Q σ la lb LA LB hR hne hOA hOB hD hptr
  have hl : lb < n := by
    have := hOB.2.1
    have : 0 < LB.length := List.length_pos_iff.2 hne
    omega
  have hnotw : ∀ a, (a < treeBase n ∨ (cutBase n ≤ a ∧ a < roundsBase n)) →
      Loc.word a ∉ o.writes := by
    intro a ha hw
    obtain ⟨x, -, hx⟩ := hwr _ hw
    rcases hx with ⟨j, hj, i, hi, he⟩ | he
    · injection he with he
      have h1 := treeAddr_ge (n := n) (x : ℕ) lb j i
      have h2 := treeAddr_lt (n := n) x.isLt hl hj hi
      have h3 := treeBase_le_cutBase (n := n)
      omega
    · injection he with he
      have := roundsAddr_ge (n := n) (x : ℕ) lb
      have h3 := treeBase_le_cutBase (n := n)
      have h4 := cutBase_le_roundsBase (n := n)
      omega
  have hmem : ∀ a, (a < treeBase n ∨ (cutBase n ≤ a ∧ a < roundsBase n)) →
      o.store.mem a = σ.mem a := fun a ha => hH.frame_mem (hnotw a ha)
  have hrmem : ∀ a, o.store.rmem a = σ.rmem a := by
    intro a
    apply hH.frame_rmem
    intro h
    obtain ⟨x, -, hx⟩ := hwr _ h
    rcases hx with ⟨_, _, _, _, he⟩ | he <;> cases he
  have htabA : ∀ u v : Fin n, tableAddr n u v < treeBase n := fun u v =>
    lt_of_lt_of_le (tableAddr_lt u.isLt v.isLt) table_lt_treeBase
  have hcut : ∀ p : ℕ, cutBase n ≤ p → p + n ≤ roundsBase n →
      cutAt n o.store.mem p = cutAt n σ.mem p := fun p h2 h3 =>
    cutAt_congr (fun w hw => hmem _ (Or.inr ⟨by omega, by omega⟩))
  have hTab' : TableOK F o.store LB.toFinset := by
    intro u hu v hv huv
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := hTab u hu v hv huv
    refine ⟨p, by rw [hmem _ (Or.inl (htabA u v))]; exact h1, h2, h3, ?_, by rw [hrmem]; exact h5⟩
    rw [hcut p h2 h3]; exact h4
  have hcov : storedCover o.store LB.toFinset = storedCover σ LB.toFinset := by
    ext C
    simp only [storedCover, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, v, hv, huv, p, h1, rfl⟩
      obtain ⟨p', h1', h2', h3', -⟩ := hTab u hu v hv huv
      rw [hmem _ (Or.inl (htabA u v)), h1'] at h1
      have hp : p' = p := by exact_mod_cast h1
      subst hp
      exact ⟨u, hu, v, hv, huv, p', h1', hcut p' h2' h3'⟩
    · rintro ⟨u, hu, v, hv, huv, p, h1, rfl⟩
      obtain ⟨p', h1', h2', h3', -⟩ := hTab u hu v hv huv
      rw [h1'] at h1
      have hp : p' = p := by exact_mod_cast h1
      subst hp
      exact ⟨u, hu, v, hv, huv, p', by rw [hmem _ (Or.inl (htabA u v))]; exact h1',
        (hcut p' h2' h3').symm⟩
  have hs : 1 ≤ LB.length := List.length_pos_iff.2 hne
  refine ⟨o, hH, hwork, fun x hx => ?_⟩
  obtain ⟨htr, hrounds⟩ := htree x hx
  obtain ⟨w, -, hw⟩ := tree_entry_mem htr le_rfl (j := Nat.clog 2 LB.length) (i := 0) le_rfl
    (by rw [roundSize_clog hs]; omega)
  have hxB : x ∉ LB := by
    intro hxB
    exact Finset.disjoint_left.1 hD (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hxB)
  refine ⟨w, ?_, ?_⟩
  · unfold rootValue
    rw [hrounds, Int.toNat_natCast]
    exact hw
  · rw [← hcov]
    exact Impl.tree_root_proxy n F hF o.store x lb LB w hne hOB.1 hxB htr hTab' hw

theorem proxy_run {n : ℕ} (Q : Oracle ℝ n) (σ : Store ℝ) (l1 s1 l2 s2 : ℕ)
    (b1 : l1 ≤ wordBound n) (b2 : s1 ≤ wordBound n) (b3 : l2 ≤ wordBound n)
    (b4 : s2 ≤ wordBound n) (o : Outcome ℝ)
    (ho : if s1 ≤ s2 then
        Halts (machine Q) algorithms Prog.pPruneEdges [(l1 : ℤ), (s1 : ℤ), (l2 : ℤ), (s2 : ℤ)] σ o
      else
        Halts (machine Q) algorithms Prog.pPruneEdges [(l2 : ℤ), (s2 : ℤ), (l1 : ℤ), (s1 : ℤ)] σ o) :
    ∃ o', Halts (machine Q) algorithms Prog.pProxySet [(l1 : ℤ), (s1 : ℤ), (l2 : ℤ), (s2 : ℤ)] σ o' ∧
      o'.store = o.store ∧ o'.work = o.work + 2 := by
  apply spec_of_halts (body := Prog.proxySetBody) rfl
  refine spec_ite (S := ∅) (evalTo_le (evalTo_natVar (i := 1) rfl b2)
    (evalTo_natVar (i := 3) rfl b4)) ?_
  by_cases h : s1 ≤ s2
  · rw [if_pos h] at ho
    have h' : ((s1 : ℤ) ≤ (s2 : ℤ)) := by exact_mod_cast h
    simp only [h', if_true, ne_eq, one_ne_zero, not_false_eq_true]
    refine spec_call_halts (S := ∅) (evalListTo_cons (evalTo_natVar (i := 0) rfl b1)
      (evalListTo_cons (evalTo_natVar (i := 1) rfl b2) (evalListTo_cons (evalTo_natVar (i := 2) rfl b3)
        (evalListTo_cons (evalTo_natVar (i := 3) rfl b4) evalListTo_nil))))
      (Q' := fun o' => o' = o) ⟨o, ho, rfl⟩ ?_
    rintro o' rfl r - r' -
    exact ⟨rfl, rfl⟩
  · rw [if_neg h] at ho
    have h' : ¬ ((s1 : ℤ) ≤ (s2 : ℤ)) := by exact_mod_cast h
    simp only [h', if_false, ne_eq, not_true_eq_false]
    refine spec_call_halts (S := ∅) (evalListTo_cons (evalTo_natVar (i := 2) rfl b3)
      (evalListTo_cons (evalTo_natVar (i := 3) rfl b4) (evalListTo_cons (evalTo_natVar (i := 0) rfl b1)
        (evalListTo_cons (evalTo_natVar (i := 1) rfl b2) evalListTo_nil))))
      (Q' := fun o' => o' = o) ⟨o, ho, rfl⟩ ?_
    rintro o' rfl r - r' -
    exact ⟨rfl, rfl⟩

end MergeThm2

open MSTCuts2027.Parallel

theorem solution :
    ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      ∀ (Q : Oracle ℝ n) (σ : Store ℝ) (l₁ l₂ : ℕ) (L₁ L₂ : List (Fin n))
        (T₁ : SimpleGraph {y // y ∈ L₁.toFinset}) (T₂ : SimpleGraph {y // y ∈ L₂.toFinset}),
        IsReady n σ → OrdOK σ l₁ L₁ → OrdOK σ l₂ L₂ → Disjoint L₁.toFinset L₂.toFinset →
        TableOK F σ L₁.toFinset → TableOK F σ L₂.toFinset →
        IsMSTOn F L₁.toFinset T₁ → IsMSTOn F L₂.toFinset T₂ →
        ∃ o : Outcome ℝ,
          Halts (machine Q) algorithms Prog.pProxySet
            [(l₁ : ℤ), (L₁.length : ℤ), (l₂ : ℤ), (L₂.length : ℤ)] σ o ∧
          o.work ≤ c * (L₁.length * L₂.length) ∧
          let P := reportedProxySet o.store.mem L₁ l₁ L₂ l₂
          P ⊆ L₁.toFinset ×ˢ L₂.toFinset ∧
          P.card = min L₁.toFinset.card L₂.toFinset.card ∧
          (∀ C : Fin n × Fin n → Finset (Fin n), (∀ q ∈ P, IsMincut F q.1 q.2 (C q)) →
            ∀ x ∈ L₁.toFinset, ∀ y ∈ L₂.toFinset,
              ∃ D ∈ storedCover σ L₁.toFinset ∪ storedCover σ L₂.toFinset ∪
                  ((P.image C : Finset (Finset (Fin n))) : Set (Finset (Fin n))),
                IsMincut F x y D) ∧
          (∃ T, FlowsNetworks.MultiTerminal.IsMaximalSpanningSubtree (mergeGraph T₁ T₂ P) T
              (capacityOn F (L₁.toFinset ∪ L₂.toFinset))) ∧
          (∀ T, FlowsNetworks.MultiTerminal.IsMaximalSpanningSubtree (mergeGraph T₁ T₂ P) T
              (capacityOn F (L₁.toFinset ∪ L₂.toFinset)) →
            IsMSTOn F (L₁.toFinset ∪ L₂.toFinset) T) := by
  obtain ⟨c, hc⟩ := MergeThm2.side
  refine ⟨2 * c + 2, ?_⟩
  intro n F hF Q σ l₁ l₂ L₁ L₂ T₁ T₂ hR hO1 hO2 hD hTab1 hTab2 hM1 hM2
  have hne1 : L₁ ≠ [] := by
    rintro rfl
    obtain ⟨⟨y, hy⟩⟩ := hM1.1.2.connected.nonempty
    simp at hy
  have hne2 : L₂ ≠ [] := by
    rintro rfl
    obtain ⟨⟨y, hy⟩⟩ := hM2.1.2.connected.nonempty
    simp at hy
  have hp1 : 1 ≤ L₁.length := List.length_pos_iff.2 hne1
  have hp2 : 1 ≤ L₂.length := List.length_pos_iff.2 hne2
  have hc1 : L₁.toFinset.card = L₁.length := List.toFinset_card_of_nodup hO1.1
  have hc2 : L₂.toFinset.card = L₂.length := List.toFinset_card_of_nodup hO2.1
  have hWB : n ≤ wordBound n := by
    unfold wordBound
    exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (n + 2))
  have b1 : l₁ ≤ wordBound n := by have := hO1.2.1; omega
  have b2 : L₁.length ≤ wordBound n := by have := hO1.2.1; omega
  have b3 : l₂ ≤ wordBound n := by have := hO2.2.1; omega
  have b4 : L₂.length ≤ wordBound n := by have := hO2.2.1; omega
  have hm : 1 ≤ L₁.length * L₂.length := Nat.one_le_iff_ne_zero.2 (by positivity)
  by_cases hle : L₁.length ≤ L₂.length
  · obtain ⟨o, hH, hw, hpx⟩ := hc n F hF Q σ l₁ l₂ L₁ L₂ hR hne2 hO1 hO2 hD hTab2
    obtain ⟨o', hH', hst, hwk⟩ := MergeThm2.proxy_run Q σ l₁ L₁.length l₂ L₂.length b1 b2 b3 b4 o
      (by rw [if_pos hle]; exact hH)
    refine ⟨o', hH', ?_, ?_⟩
    · rw [hwk]
      nlinarith
    have hP : reportedProxySet o'.store.mem L₁ l₁ L₂ l₂ = (L₁.toFinset ×ˢ L₂.toFinset).filter
        (fun q => rootValue n o.store.mem q.1 l₂ = (q.2 : ℕ)) := by
      rw [hst]; unfold reportedProxySet; rw [if_pos hle]
    dsimp only
    rw [hP]
    have hpx' : ∀ x, x ∈ L₁.toFinset → ∃ a : Fin n, rootValue n o.store.mem x l₂ = ((a : ℕ) : ℤ) ∧
        IsProxyEdge F x L₂.toFinset (storedCover σ L₂.toFinset) a :=
      fun x hx => hpx x (List.mem_toFinset.1 hx)
    choose! g hg1 hg2 using hpx'
    have hmemP : ∀ q : Fin n × Fin n, q ∈ (L₁.toFinset ×ˢ L₂.toFinset).filter
        (fun q => rootValue n o.store.mem q.1 l₂ = (q.2 : ℕ)) ↔ q.1 ∈ L₁.toFinset ∧ q.2 = g q.1 := by
      rintro ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, -⟩, h⟩
        refine ⟨hx, ?_⟩
        rw [hg1 x hx] at h
        exact Fin.ext (by exact_mod_cast h.symm)
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨hx, (hg2 x hx).1⟩, hg1 x hx⟩
    refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · rw [min_eq_left (by rw [hc1, hc2]; exact hle)]
      refine Finset.card_nbij' Prod.fst (fun x => (x, g x)) ?_ ?_ ?_ ?_
      · intro q hq; exact ((hmemP q).1 hq).1
      · intro x hx; exact (hmemP _).2 ⟨hx, rfl⟩
      · intro q hq
        obtain ⟨-, h⟩ := (hmemP q).1 hq
        simp only
        rw [← h]
      · intro x _; rfl
    · intro C hC x hx y hy
      rcases (hg2 x hx).2.1 y hy with ⟨D, hD, hDm⟩ | hall
      · exact ⟨D, Or.inl (Or.inr hD), hDm⟩
      · refine ⟨C (x, g x), Or.inr ?_, hall _ (hC _ ((hmemP _).2 ⟨hx, rfl⟩))⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨(x, g x), (hmemP _).2 ⟨hx, rfl⟩, rfl⟩
    · refine MergeThm2.merge_mst F _ _ hD T₁ T₂ hM1 hM2 _ ?_
      intro u hu v hv
      exact Or.inl ⟨g u, (hg2 u hu).1, (hmemP _).2 ⟨hu, rfl⟩, (hg2 u hu).2.2 v hv⟩
  · have hle' : L₂.length < L₁.length := by omega
    obtain ⟨o, hH, hw, hpx⟩ := hc n F hF Q σ l₂ l₁ L₂ L₁ hR hne1 hO2 hO1 hD.symm hTab1
    obtain ⟨o', hH', hst, hwk⟩ := MergeThm2.proxy_run Q σ l₁ L₁.length l₂ L₂.length b1 b2 b3 b4 o
      (by rw [if_neg hle]; exact hH)
    refine ⟨o', hH', ?_, ?_⟩
    · rw [hwk]
      rw [mul_comm L₂.length] at hw
      nlinarith
    have hP : reportedProxySet o'.store.mem L₁ l₁ L₂ l₂ = (L₁.toFinset ×ˢ L₂.toFinset).filter
        (fun q => rootValue n o.store.mem q.2 l₁ = (q.1 : ℕ)) := by
      rw [hst]; unfold reportedProxySet; rw [if_neg hle]
    dsimp only
    rw [hP]
    have hpx' : ∀ y, y ∈ L₂.toFinset → ∃ a : Fin n, rootValue n o.store.mem y l₁ = ((a : ℕ) : ℤ) ∧
        IsProxyEdge F y L₁.toFinset (storedCover σ L₁.toFinset) a :=
      fun y hy => hpx y (List.mem_toFinset.1 hy)
    choose! g hg1 hg2 using hpx'
    have hmemP : ∀ q : Fin n × Fin n, q ∈ (L₁.toFinset ×ˢ L₂.toFinset).filter
        (fun q => rootValue n o.store.mem q.2 l₁ = (q.1 : ℕ)) ↔ q.2 ∈ L₂.toFinset ∧ q.1 = g q.2 := by
      rintro ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨-, hy⟩, h⟩
        refine ⟨hy, ?_⟩
        rw [hg1 y hy] at h
        exact Fin.ext (by exact_mod_cast h.symm)
      · rintro ⟨hy, rfl⟩
        exact ⟨⟨(hg2 y hy).1, hy⟩, hg1 y hy⟩
    refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · rw [min_eq_right (by rw [hc1, hc2]; exact hle'.le)]
      refine Finset.card_nbij' Prod.snd (fun y => (g y, y)) ?_ ?_ ?_ ?_
      · intro q hq; exact ((hmemP q).1 hq).1
      · intro y hy; exact (hmemP _).2 ⟨hy, rfl⟩
      · intro q hq
        obtain ⟨-, h⟩ := (hmemP q).1 hq
        simp only
        rw [← h]
      · intro y _; rfl
    · intro C hC x hx y hy
      rcases (hg2 y hy).2.1 x hx with ⟨D, hD, hDm⟩ | hall
      · exact ⟨D, Or.inl (Or.inl hD), (isMincut_comm F y x D).1 hDm⟩
      · have hq : (g y, y) ∈ (L₁.toFinset ×ˢ L₂.toFinset).filter
            (fun q => rootValue n o.store.mem q.2 l₁ = (q.1 : ℕ)) := (hmemP _).2 ⟨hy, rfl⟩
        refine ⟨C (g y, y), Or.inr ?_, ?_⟩
        · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨(g y, y), hq, rfl⟩
        · exact (isMincut_comm F y x _).1 (hall _ ((isMincut_comm F _ _ _).1 (hC _ hq)))
    · refine MergeThm2.merge_mst F _ _ hD T₁ T₂ hM1 hM2 _ ?_
      intro u hu v hv
      refine Or.inr ⟨g v, (hg2 v hv).1, (hmemP _).2 ⟨hv, rfl⟩, ?_⟩
      have := (hg2 v hv).2.2 u hu
      rw [lam_comm F v u, lam_comm F v (g v)] at this
      exact this
