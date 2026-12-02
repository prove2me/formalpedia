-- Prove2me | solution 1 for SunMinCut.Cactus.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:23:24.904587+00:00
-- url     : https://prove2.me/submissions/00e3160b-436b-4952-bc46-5fbf6aa20a8c

import Mathlib
import Definitions.hex_cc.hex_e6.Def_SunMinCut_Cactus_Graph
import Definitions.hex_64.hex_49.Def_SunMinCut_Cactus_Processes

section
namespace SunMinCut.Dev.L25
open SunMinCut.Cactus

section generic
variable {V : Type*} [DecidableEq V]

lemma reach_of_adj {X Y : SimpleGraph V} (h : ∀ a b, X.Adj a b → Y.Reachable a b) {x y : V}
    (hxy : X.Reachable x y) : Y.Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

lemma walk_split {X Y : SimpleGraph V} {a b : V} (w : X.Walk a b) (hw : w.IsPath) (c d : V)
    (hg : s(c, d) ∈ w.edges) (hY : ∀ e' ∈ w.edges, e' ≠ s(c, d) → e' ∈ Y.edgeSet) :
    (Y.Reachable a c ∧ Y.Reachable d b) ∨ (Y.Reachable a d ∧ Y.Reachable c b) := by
  induction w with
  | nil => simp at hg
  | @cons x y z h p ih =>
    have hp : p.IsPath := hw.of_cons
    have hnd := hw.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hg
    by_cases hxy : s(x, y) = s(c, d)
    · have hnot : s(c, d) ∉ p.edges := hxy ▸ hnd.1
      have hall : ∀ e' ∈ p.edges, e' ∈ Y.edgeSet := fun e' he' =>
        hY e' (by simp [he']) (fun h' => hnot (h' ▸ he'))
      have hr : Y.Reachable y z := ⟨p.transfer Y hall⟩
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hr⟩
    · have hin : s(c, d) ∈ p.edges := by
        rcases hg with h' | h'
        · exact absurd h'.symm hxy
        · exact h'
      have hadj : Y.Adj x y := hY _ (by simp) hxy
      have := ih hp hin (fun e' he' hne => hY e' (by simp [he']) hne)
      have hxr : Y.Reachable x y := hadj.reachable
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hxr.trans h1, h2⟩
      · exact Or.inr ⟨hxr.trans h1, h2⟩

lemma reach_iff_path_edges {T H : SimpleGraph V} (hT : T.IsAcyclic) (hle : H ≤ T) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) :
    H.Reachable u v ↔ ∀ e ∈ p.edges, e ∈ H.edgeSet := by
  constructor
  · rintro ⟨w⟩
    have hq : w.bypass.IsPath := w.bypass_isPath
    have heq := (hT.subsingleton_path u v).elim ⟨p, hp⟩ ⟨w.bypass.mapLe hle, hq.mapLe hle⟩
    have := congrArg (fun q => q.1.edges) heq
    simp only [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
    intro e he
    rw [this] at he
    exact w.bypass.edges_subset_edgeSet he
  · intro h
    exact ⟨p.transfer H h⟩

lemma not_reach_delete {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) (g : Sym2 V) (hg : g ∈ p.edges) :
    ¬ (T.deleteEdges {g}).Reachable u v := by
  rw [reach_iff_path_edges hT (SimpleGraph.deleteEdges_le _) p hp]
  intro h
  have := h g hg
  simp at this

lemma reach_replace {X Y : SimpleGraph V} {u v : V} (p : X.Walk u v) (hp : p.IsPath) (g : Sym2 V)
    (hg : g ∈ p.edges) (hY1 : ∀ e ∈ p.edges, e ≠ g → e ∈ Y.edgeSet) (hY2 : Y.Reachable u v)
    (c d : V) (hcd : g = s(c, d)) : Y.Reachable c d := by
  subst hcd
  rcases walk_split p hp c d hg hY1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1.symm.trans (hY2.trans h2.symm)
  · exact (h1.symm.trans (hY2.trans h2.symm)).symm

lemma reach_sup_congr {X Y E : SimpleGraph V} (h : ∀ x y, X.Reachable x y ↔ Y.Reachable x y)
    (x y : V) : (X ⊔ E).Reachable x y ↔ (Y ⊔ E).Reachable x y := by
  constructor
  · apply reach_of_adj
    intro a b hab
    rcases hab with hab | hab
    · exact ((h a b).1 hab.reachable).mono le_sup_left
    · exact SimpleGraph.Adj.reachable (show (Y ⊔ E).Adj a b from Or.inr hab)
  · apply reach_of_adj
    intro a b hab
    rcases hab with hab | hab
    · exact ((h a b).2 hab.reachable).mono le_sup_left
    · exact SimpleGraph.Adj.reachable (show (X ⊔ E).Adj a b from Or.inr hab)

lemma reach_swap {X : SimpleGraph V} {u v : V} (huv : u ≠ v) (p : X.Walk u v) (hp : p.IsPath)
    (g : Sym2 V) (hg : g ∈ p.edges) (x y : V) :
    (X.deleteEdges {g} ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x y ↔ X.Reachable x y := by
  constructor
  · apply reach_of_adj
    intro a b hab
    rcases hab with hab | hab
    · exact (SimpleGraph.deleteEdges_le _ hab).reachable
    · rw [SimpleGraph.fromEdgeSet_adj] at hab
      have h0 := hab.1
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h0
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨p⟩
      · rw [h1, h2]; exact SimpleGraph.Reachable.symm (⟨p⟩ : X.Reachable u v)
  · apply reach_of_adj
    intro a b hab
    by_cases hg' : s(a, b) = g
    · refine reach_replace p hp g hg ?_ ?_ a b hg'.symm
      · intro e he hne
        have h1 := p.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges]
        left
        exact ⟨h1, by simpa using hne⟩
      · exact SimpleGraph.Adj.reachable (show (X.deleteEdges {g} ⊔
          SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v from
          Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, huv⟩))
    · exact SimpleGraph.Adj.reachable (show (X.deleteEdges {g} ⊔
          SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b from
          Or.inl (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, by simpa using hg'⟩))

end generic

section graphs
variable {n : ℕ} (s s' : HTree n) (f g : Sym2 (Fin n))

lemma heightAtLeast_adj (t : HTree n) (j : ℕ) (a b : Fin n) :
    (heightAtLeast t j).Adj a b ↔ a ≠ b ∧ t.T.Adj a b ∧ j ≤ t.ht s(a, b) := by
  simp [heightAtLeast, SimpleGraph.fromEdgeSet_adj, SimpleGraph.mem_edgeSet]
  tauto

lemma graphs_ge (hnd : ¬ f.IsDiag) (hT' : s'.T = s.T.deleteEdges {g} ⊔ SimpleGraph.fromEdgeSet {f})
    (hht : s'.ht = Function.update s.ht f (s.ht g + 1)) (hgT : g ∈ s.T.edgeSet)
    (hfg : f ∉ s.T.edgeSet ∨ f = g) (j : ℕ) (hj : s.ht g + 2 ≤ j) :
    heightAtLeast s' j = heightAtLeast s j := by
  ext a b
  rw [heightAtLeast_adj, heightAtLeast_adj, hT', hht]
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    SimpleGraph.fromEdgeSet_adj, Function.update_apply]
  by_cases hf : s(a, b) = f
  · subst hf
    rcases hfg with h | h
    · have : ¬ s.T.Adj a b := fun h' => h h'
      simp [this]; omega
    · subst h
      have : s.ht s(a, b) < j := by omega
      simp
      intro _
      constructor
      · intro h; omega
      · rintro ⟨_, h⟩; omega
  · by_cases hg' : s(a, b) = g
    · subst hg'
      have : s.ht s(a, b) < j := by omega
      simp [hf]
      all_goals (intros; omega)
    · simp [hf, hg']
      all_goals tauto

lemma graphs_eq (hnd : ¬ f.IsDiag) (hT' : s'.T = s.T.deleteEdges {g} ⊔ SimpleGraph.fromEdgeSet {f})
    (hht : s'.ht = Function.update s.ht f (s.ht g + 1)) (hgT : g ∈ s.T.edgeSet)
    (hfg : f ∉ s.T.edgeSet ∨ f = g) :
    heightAtLeast s' (s.ht g + 1) = heightAtLeast s (s.ht g + 1) ⊔ SimpleGraph.fromEdgeSet {f} := by
  ext a b
  rw [heightAtLeast_adj, hT', hht]
  simp only [heightAtLeast_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    SimpleGraph.fromEdgeSet_adj, Function.update_apply]
  by_cases hf : s(a, b) = f
  · subst hf
    have hab : a ≠ b := by
      intro h; apply hnd; subst h; simp
    simp [hab]
  · by_cases hg' : s(a, b) = g
    · subst hg'
      simp [hf]
    · simp [hf, hg']
      all_goals tauto

lemma graphs_le (hnd : ¬ f.IsDiag) (hT' : s'.T = s.T.deleteEdges {g} ⊔ SimpleGraph.fromEdgeSet {f})
    (hht : s'.ht = Function.update s.ht f (s.ht g + 1)) (hgT : g ∈ s.T.edgeSet)
    (hfg : f ∉ s.T.edgeSet ∨ f = g) (j : ℕ) (hj : j ≤ s.ht g) :
    heightAtLeast s' j = (heightAtLeast s j).deleteEdges {g} ⊔ SimpleGraph.fromEdgeSet {f} := by
  ext a b
  rw [heightAtLeast_adj, hT', hht]
  simp only [heightAtLeast_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    SimpleGraph.fromEdgeSet_adj, Function.update_apply]
  by_cases hf : s(a, b) = f
  · subst hf
    have hab : a ≠ b := by
      intro h; apply hnd; subst h; simp
    simp [hab]
    omega
  · by_cases hg' : s(a, b) = g
    · subst hg'
      simp [hf]
    · simp [hf, hg']
      all_goals tauto

end graphs

section ff
variable {n : ℕ}

lemma firstFit_append (arr : List (Sym2 (Fin n))) (f : Sym2 (Fin n)) :
    firstFit (arr ++ [f]) = firstFit arr ++ [(f, firstFitLayer (firstFit arr) f)] := by
  unfold firstFit
  rw [List.foldl_append]
  simp

lemma layerGraph_append (asg : List (Sym2 (Fin n) × ℕ)) (f : Sym2 (Fin n)) (l j : ℕ) :
    layerGraph (asg ++ [(f, l)]) j =
      layerGraph asg j ⊔ (if j = l then SimpleGraph.fromEdgeSet {f} else ⊥) := by
  unfold layerGraph
  have : {x | (x, j) ∈ asg ++ [(f, l)]} =
      {x | (x, j) ∈ asg} ∪ (if j = l then {f} else ∅) := by
    ext x
    by_cases hj : j = l
    · subst hj; simp [or_comm, eq_comm]
    · simp [hj]
  rw [this, SimpleGraph.fromEdgeSet_union]
  split_ifs <;> simp

lemma forestB_append (arr : List (Sym2 (Fin n))) (f : Sym2 (Fin n)) (j : ℕ) :
    forestB (arr ++ [f]) j = forestB arr j ⊔
      (if j = firstFitLayer (firstFit arr) f then SimpleGraph.fromEdgeSet {f} else ⊥) := by
  unfold forestB
  rw [firstFit_append, layerGraph_append]

end ff

section step
variable {n : ℕ}

def Inv (arr : List (Sym2 (Fin n))) (s : HTree n) : Prop :=
  s.T.IsTree ∧ ∀ j, 1 ≤ j → ∀ x y, (forestB arr j).Reachable x y ↔ (heightAtLeast s j).Reachable x y

lemma heightAtLeast_le (s : HTree n) (j : ℕ) : heightAtLeast s j ≤ s.T := by
  intro a b h
  exact ((heightAtLeast_adj s j a b).1 h).2.1

lemma path_mem_heightAtLeast (s : HTree n) (j : ℕ) {u v : Fin n} (p : s.T.Walk u v)
    (e : Sym2 (Fin n)) (he : e ∈ p.edges) : e ∈ (heightAtLeast s j).edgeSet ↔ j ≤ s.ht e := by
  have heT : e ∈ s.T.edgeSet := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, heightAtLeast_adj]
    have hadj : s.T.Adj a b := heT
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨hadj.ne, hadj, h⟩

lemma reach_height_iff (s : HTree n) (hT : s.T.IsAcyclic) (j : ℕ) {u v : Fin n}
    (p : s.T.Walk u v) (hp : p.IsPath) :
    (heightAtLeast s j).Reachable u v ↔ ∀ e ∈ p.edges, j ≤ s.ht e := by
  rw [reach_iff_path_edges hT (heightAtLeast_le s j) p hp]
  constructor
  · intro h e he; exact (path_mem_heightAtLeast s j p e he).1 (h e he)
  · intro h e he; exact (path_mem_heightAtLeast s j p e he).2 (h e he)

lemma hfg_of (s : HTree n) (hT : s.T.IsAcyclic) {u v : Fin n} (p : s.T.Walk u v) (hp : p.IsPath)
    (g : Sym2 (Fin n)) (hg : g ∈ p.edges) : s(u, v) ∉ s.T.edgeSet ∨ s(u, v) = g := by
  by_cases hadj : s.T.Adj u v
  · right
    have := (hT.subsingleton_path u v).elim ⟨p, hp⟩ (SimpleGraph.Path.singleton hadj)
    have h2 := congrArg (fun q => q.1.edges) this
    simp only [SimpleGraph.Path.singleton, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil] at h2
    rw [h2] at hg
    have := List.mem_singleton.1 hg
    exact this.symm
  · left; exact hadj

lemma layer_eq (arr : List (Sym2 (Fin n))) (s : HTree n) (hI : Inv arr s) {u v : Fin n}
    (p : s.T.Walk u v) (hp : p.IsPath) (g : Sym2 (Fin n)) (hg : g ∈ p.edges)
    (hmin : ∀ g' ∈ p.edges, s.ht g ≤ s.ht g') :
    firstFitLayer (firstFit arr) s(u, v) = s.ht g + 1 := by
  have hacyc := hI.1.isAcyclic
  -- reachability in forestB j for j ≥ 1
  have hreach : ∀ j, 1 ≤ j → ((forestB arr j).Reachable u v ↔ j ≤ s.ht g) := by
    intro j hj
    rw [hI.2 j hj, reach_height_iff s hacyc j p hp]
    constructor
    · intro h; exact h g hg
    · intro h e he; exact h.trans (hmin e he)
  unfold firstFitLayer
  have hout : ((Quot.out s(u, v)).1 = u ∧ (Quot.out s(u, v)).2 = v) ∨
      ((Quot.out s(u, v)).1 = v ∧ (Quot.out s(u, v)).2 = u) := by
    have h0 : s(u, v) = s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) :=
      (Quot.out_eq s(u, v)).symm
    rw [Sym2.eq_iff] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hiff : ∀ j, 1 ≤ j → ((layerGraph (firstFit arr) j).Reachable (Quot.out s(u, v)).1
      (Quot.out s(u, v)).2 ↔ j ≤ s.ht g) := by
    intro j hj
    have := hreach j hj
    unfold forestB at this
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact this
    · rw [h1, h2, SimpleGraph.reachable_comm]; exact this
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [hiff _ (by omega)]; omega
  · rintro j ⟨hj1, hj2⟩
    by_contra hlt
    push Not at hlt
    exact hj2 ((hiff j hj1).2 (by omega))

lemma step_inv (arr : List (Sym2 (Fin n))) (s s' : HTree n) (f : Sym2 (Fin n))
    (hnd : ¬ f.IsDiag) (hI : Inv arr s) (hS : HStep s f s') : Inv (arr ++ [f]) s' := by
  obtain ⟨u, v, hf, p, hp, g, hg, hmin, hT', hht⟩ := hS
  subst hf
  have hacyc := hI.1.isAcyclic
  have hgT : g ∈ s.T.edgeSet := p.edges_subset_edgeSet hg
  have hfg := hfg_of s hacyc p hp g hg
  have huv : u ≠ v := fun h => hnd (by subst h; simp)
  have hℓ := layer_eq arr s hI p hp g hg hmin
  have hnotreach : ¬ (s.T.deleteEdges {g}).Reachable u v := not_reach_delete hacyc p hp g hg
  have hT'adj : s'.T.Adj u v := by
    rw [hT']
    exact Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, huv⟩)
  have hmemT' : ∀ e ∈ s.T.edgeSet, e ≠ g → e ∈ s'.T.edgeSet := by
    intro e he hne
    rw [hT', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges]
    left
    exact ⟨he, by simpa using hne⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- connected
    have hpre : s'.T.Preconnected := by
      intro x y
      apply reach_of_adj _ (hI.1.connected.preconnected x y)
      intro a b hab
      by_cases hg' : s(a, b) = g
      · refine reach_replace p hp g hg ?_ hT'adj.reachable a b hg'.symm
        intro e he hne
        exact hmemT' e (p.edges_subset_edgeSet he) hne
      · exact SimpleGraph.Adj.reachable (hmemT' _ hab hg')
    exact { preconnected := hpre, nonempty := hI.1.connected.nonempty }
  · -- acyclic
    rw [hT']
    exact (hacyc.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hnotreach
  · intro j hj x y
    rw [forestB_append, hℓ]
    rcases lt_trichotomy j (s.ht g + 1) with hlt | heq | hgt
    · -- j ≤ h
      rw [if_neg (by omega), sup_bot_eq, hI.2 j hj x y,
        graphs_le s s' _ g hnd hT' hht hgT hfg j (by omega)]
      have hXp : ∀ e ∈ p.edges, e ∈ (heightAtLeast s j).edgeSet := fun e he =>
        (path_mem_heightAtLeast s j p e he).2 ((by omega : j ≤ s.ht g).trans (hmin e he))
      have := reach_swap (X := heightAtLeast s j) huv (p.transfer _ hXp)
        (hp.transfer hXp) g (by rw [SimpleGraph.Walk.edges_transfer]; exact hg) x y
      exact this.symm
    · rw [if_pos heq, hI.2 j hj |> fun h => reach_sup_congr h x y,
        heq, graphs_eq s s' _ g hnd hT' hht hgT hfg]
    · rw [if_neg (by omega), sup_bot_eq, hI.2 j hj x y,
        graphs_ge s s' _ g hnd hT' hht hgT hfg j (by omega)]

lemma exists_edge (hn : 2 ≤ n) (t : SimpleGraph (Fin n)) (hc : t.Connected) :
    t.edgeSet.Nonempty := by
  obtain ⟨w⟩ := hc.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  cases w with
  | cons h _ => exact ⟨s(_, _), h⟩

lemma connected_height_iff (hn : 2 ≤ n) (s : HTree n) (hT : s.T.IsTree) (j : ℕ) :
    (heightAtLeast s j).Connected ↔ ∀ e ∈ s.T.edgeSet, j ≤ s.ht e := by
  constructor
  · intro hc e he
    by_contra hlt
    push Not at hlt
    induction e using Sym2.ind with
    | _ a b =>
      have hab : s.T.Adj a b := he
      obtain ⟨w⟩ := hc.preconnected a b
      have hle : heightAtLeast s j ≤ s.T.deleteEdges {s(a, b)} := by
        intro x y hxy
        rw [heightAtLeast_adj] at hxy
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hxy.2.1, ?_⟩
        intro h
        rw [Set.mem_singleton_iff] at h
        rw [h] at hxy
        omega
      have hbr := (SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT.isAcyclic) he
      rw [SimpleGraph.isBridge_iff] at hbr
      exact hbr (SimpleGraph.Reachable.mono hle ⟨w⟩)
  · intro h
    have : heightAtLeast s j = s.T := by
      ext a b
      rw [heightAtLeast_adj]
      constructor
      · intro h'; exact h'.2.1
      · intro h'; exact ⟨h'.ne, h', h _ h'⟩
    rw [this]
    exact hT.connected

lemma step_min_le (s s' : HTree n) (f : Sym2 (Fin n)) (hnd : ¬ f.IsDiag)
    (hacyc : s.T.IsAcyclic) (hS : HStep s f s') (m : ℕ)
    (h : ∃ e ∈ s.T.edgeSet, s.ht e ≤ m) : ∃ e ∈ s'.T.edgeSet, s'.ht e ≤ m + 1 := by
  obtain ⟨u, v, hf, p, hp, g, hg, hmin, hT', hht⟩ := hS
  subst hf
  have hfg := hfg_of s hacyc p hp g hg
  obtain ⟨e0, he0, hle0⟩ := h
  by_cases hge : e0 = g
  · subst hge
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [hT', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
      right
      exact ⟨rfl, by simpa using hnd⟩
    · rw [hht]; simp; omega
  · have hne : e0 ≠ s(u, v) := by
      intro h'
      rcases hfg with h1 | h1
      · exact h1 (h' ▸ he0)
      · exact hge (h'.trans h1)
    refine ⟨e0, ?_, ?_⟩
    · rw [hT', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges]
      left
      exact ⟨he0, by simpa using hge⟩
    · rw [hht, Function.update_of_ne hne]; omega

lemma inv_zero (hn : 2 ≤ n) (s : HTree n) (hT : s.T.IsTree) (h0 : ∀ f, s.ht f = 0) :
    Inv ([] : List (Sym2 (Fin n))) s := by
  refine ⟨hT, fun j hj x y => ?_⟩
  have h1 : forestB ([] : List (Sym2 (Fin n))) j = ⊥ := by
    unfold forestB firstFit layerGraph
    simp
  have h2 : heightAtLeast s j = ⊥ := by
    ext a b
    rw [heightAtLeast_adj, h0]
    simp
    omega
  rw [h1, h2]

lemma inv_all (hn : 2 ≤ n) (arr : List (Sym2 (Fin n))) (harr : ∀ f ∈ arr, ¬ f.IsDiag)
    (states : ℕ → HTree n) (hrun : HRun arr states) :
    ∀ k, k ≤ arr.length → Inv (arr.take k) (states k) := by
  intro k
  induction k with
  | zero => intro _; simpa using inv_zero hn (states 0) hrun.1 hrun.2.1
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hlt : k < arr.length := by omega
    have e : arr.take (k + 1) = arr.take k ++ [arr[k]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt]; rfl
    rw [e]
    exact step_inv (arr.take k) (states k) (states (k + 1)) arr[k]
      (harr _ (List.getElem_mem hlt)) h1 (hrun.2.2 k hlt)

lemma min_all (hn : 2 ≤ n) (arr : List (Sym2 (Fin n))) (harr : ∀ f ∈ arr, ¬ f.IsDiag)
    (states : ℕ → HTree n) (hrun : HRun arr states) :
    ∀ k, k ≤ arr.length → ∃ e ∈ (states k).T.edgeSet, (states k).ht e ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨e, he⟩ := exists_edge hn (states 0).T (hrun.1.connected)
    exact ⟨e, he, by rw [hrun.2.1 e]⟩
  | succ k ih =>
    intro hk
    have hlt : k < arr.length := by omega
    have := step_min_le (states k) (states (k + 1)) arr[k] (harr _ (List.getElem_mem hlt))
      (inv_all hn arr harr states hrun k (by omega)).1.isAcyclic (hrun.2.2 k hlt) k (ih (by omega))
    exact this

end step

end SunMinCut.Dev.L25

namespace SunMinCut.Cactus
open SunMinCut.Dev.L25

theorem chk_lemma_2_5 (n : ℕ) (hn : 2 ≤ n) (arr : List (Sym2 (Fin n)))
    (harr : ∀ f ∈ arr, ¬ f.IsDiag) (states : ℕ → HTree n) (hrun : HRun arr states)
    (k : ℕ) (hk : k ≤ arr.length) :
    (∀ j, 1 ≤ j → ∀ x y : Fin n,
      (forestB (arr.take k) j).Reachable x y ↔ (heightAtLeast (states k) j).Reachable x y) ∧
    (∃ g ∈ (states k).T.edgeSet, (states k).ht g = completeCount (arr.take k) ∧
      ∀ g' ∈ (states k).T.edgeSet, (states k).ht g ≤ (states k).ht g') ∧
    ∀ j, 1 ≤ j → ((forestB (arr.take k) j).Connected ↔ j ≤ completeCount (arr.take k)) := by
  classical
  have hI := inv_all hn arr harr states hrun k hk
  obtain ⟨e1, he1, hle1⟩ := min_all hn arr harr states hrun k hk
  obtain ⟨g0, hg0, hmin⟩ := Set.exists_min_image (states k).T.edgeSet (fun e => (states k).ht e)
    (Set.toFinite _) ⟨e1, he1⟩
  have hmm : (states k).ht g0 ≤ k := (hmin e1 he1).trans hle1
  have hconn : ∀ j, 1 ≤ j → ((forestB (arr.take k) j).Connected ↔ j ≤ (states k).ht g0) := by
    intro j hj
    have h1 : (forestB (arr.take k) j).Connected ↔ (heightAtLeast (states k) j).Connected := by
      rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
      unfold SimpleGraph.Preconnected
      simp only [hI.2 j hj]
    rw [h1, connected_height_iff hn (states k) hI.1 j]
    constructor
    · intro h; exact h g0 hg0
    · intro h e he; exact h.trans (hmin e he)
  have hcount : completeCount (arr.take k) = (states k).ht g0 := by
    unfold completeCount
    have hlen : (arr.take k).length = k := by simp; omega
    rw [hlen]
    have : (Finset.Icc 1 k).filter (fun j => (forestB (arr.take k) j).Connected) =
        Finset.Icc 1 ((states k).ht g0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (hconn j h1).1 h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, (hconn j h1).2 h2⟩
    rw [this]
    simp
  refine ⟨hI.2, ⟨g0, hg0, hcount.symm, hmin⟩, fun j hj => ?_⟩
  rw [hconn j hj, hcount]

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_lemma_2_5 := @SunMinCut.Cactus.chk_lemma_2_5
