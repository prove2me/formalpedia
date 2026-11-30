-- Prove2me | solution 1 for CombOpt.SpanningTree.cut_property
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:02:29.038125+00:00
-- url     : https://prove2.me/submissions/2dafcd01-8ce6-4921-ba56-bf01a65f1e46

import Mathlib
import Definitions.hex_a1.hex_d5.Def_CombOpt_SpanningTree_Graph_IsMST
import Definitions.hex_28.hex_d5.Def_CombOpt_SpanningTree_Graph_cut
import Definitions.hex_c2.hex_cd.Def_CombOpt_SpanningTree_Graph_Walk_support

/-!
Informal proof. Let `T` be an MST with `B ⊆ T`, and let `e ∈ δ(A)` have minimum cost on `δ(A)`,
with `δ(A) ∩ B = ∅`. If `e ∈ T`, `T` works. Otherwise `e` has an end `a ∈ A` and an end `b ∉ A`.
`T` is connected, so it has a walk from `a` to `b`; dropping the closed detours gives a path from
`a` to `b` with distinct nodes and edges in `T`. This path starts in `A` and ends outside `A`, so
one of its edges `f` lies in `δ(A)`. Then `f ∈ T`, `f ∉ B` (as `δ(A) ∩ B = ∅`) and `c e ≤ c f`.
By Lemma 2.7 (tree exchange, proved below as `tree_exchange_aux`), `T' = (T ∪ {e}) \ {f}` is a
spanning tree, and `c(T') = c(T) + c e − c f ≤ c(T)`, so `T'` is an MST. It contains `e` and
`B ⊆ T \ {f}`.

Lemma 2.7: split the path at `f` into `p₁ : v → a'`, `f`, `p₂ : b' → w`. Distinct nodes keep `f`
off `p₁` and `p₂`, so `p₂, e, p₁` joins the ends of `f` inside `T'`, and rerouting walks through
it shows `T'` is connected. `|T'| = |T| = |V| − 1`, and a connected edge set of that size is a
forest (Lemma 2.2).
-/


namespace TreeExchangeAux

variable {V E : Type*} (G : CombOpt.SpanningTree.Graph V E)

def simpleOf (F : Finset E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ F, G.ends e = s(x, y)
  symm := ⟨fun _ _ ⟨h, e, he, h'⟩ => ⟨fun h'' => h h''.symm, e, he, h'.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reach {F : Finset E} {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ F) :
    (simpleOf G F).Reachable u v := by
  induction p with
  | nil v => exact SimpleGraph.Reachable.refl _
  | @cons x y z e h p ih =>
    have ih' := ih (fun e' he' => hp e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    by_cases hxy : x = y
    · subst hxy; exact ih'
    · exact (show (simpleOf G F).Adj x y from
        ⟨hxy, e, hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]), h⟩).reachable.trans ih'

theorem card_le [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F) :
    Fintype.card V ≤ F.card + 1 := by
  classical
  have hc : (simpleOf G F).Connected :=
    SimpleGraph.Connected.mk (fun u v => let ⟨p, hp⟩ := hF u v; reach G p hp)
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  have h2 : (simpleOf G F).edgeFinset ⊆ F.image G.ends := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      obtain ⟨-, e, he, h⟩ := hz
      exact Finset.mem_image.mpr ⟨e, he, h⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  omega

def app : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (app p q)

theorem app_edges {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (app G p q).edges = p.edges ++ q.edges := by
  induction p with
  | nil v => rfl
  | cons e h p ih => simp [app, CombOpt.SpanningTree.Graph.Walk.edges, ih]

def rev : {u v : V} → G.Walk u v → G.Walk v u
  | _, _, .nil v => .nil v
  | _, _, .cons e h p => app G (rev p) (.cons e (h.trans Sym2.eq_swap) (.nil _))

theorem rev_edges {u v : V} (p : G.Walk u v) (e : E) : e ∈ (rev G p).edges ↔ e ∈ p.edges := by
  induction p with
  | nil v => rfl
  | cons e' h p ih =>
    simp [rev, app_edges, CombOpt.SpanningTree.Graph.Walk.edges, ih, or_comm]

theorem reroute [DecidableEq E] {F : Finset E} {e0 : E} {a b : V} (h0 : G.ends e0 = s(a, b)) (q : G.Walk b a)
    (hq : ∀ e ∈ q.edges, e ∈ F.erase e0) {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ F) : ∃ p' : G.Walk u v, ∀ e ∈ p'.edges, e ∈ F.erase e0 := by
  induction p with
  | nil v => exact ⟨.nil v, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | @cons x y z e h p ih =>
    obtain ⟨p', hp'⟩ :=
      ih (fun e' he' => hp e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    by_cases he : e = e0
    · subst he
      rw [h0, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨app G (rev G q) p', fun f hf => ?_⟩
        rw [app_edges, List.mem_append, rev_edges] at hf
        rcases hf with hf | hf
        · exact hq f hf
        · exact hp' f hf
      · refine ⟨app G q p', fun f hf => ?_⟩
        rw [app_edges, List.mem_append] at hf
        rcases hf with hf | hf
        · exact hq f hf
        · exact hp' f hf
    · refine ⟨.cons e h p', fun f hf => ?_⟩
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact Finset.mem_erase.mpr ⟨he, hp f (by simp [CombOpt.SpanningTree.Graph.Walk.edges])⟩
      · exact hp' f hf

theorem forest_of_card [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F)
    (hcard : (F.card : ℤ) = Fintype.card V - 1) : G.IsForest F := by
  classical
  rintro ⟨v, p, ⟨hnd, -, hlen⟩, hpF⟩
  cases p with
  | nil => simp [CombOpt.SpanningTree.Graph.Walk.edges] at hlen
  | @cons _ w _ e0 h q =>
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.nodup_cons] at hnd
    have he0 : e0 ∈ F := hpF e0 (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
    have hq : ∀ e ∈ q.edges, e ∈ F.erase e0 := fun e he =>
      Finset.mem_erase.mpr ⟨fun h' => hnd.1 (by rw [← h']; exact he),
        hpF e (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he])⟩
    have hF' : G.SpanConnected (F.erase e0) := fun u u' =>
      let ⟨p, hp⟩ := hF u u'
      reroute G h q hq p hp
    have h1 := card_le G hF'
    rw [Finset.card_erase_of_mem he0] at h1
    have h2 : 1 ≤ F.card := Finset.card_pos.mpr ⟨e0, he0⟩
    omega

noncomputable def lift {F : Finset E} : {u v : V} → (simpleOf G F).Walk u v → G.Walk u v
  | _, _, .nil => .nil _
  | _, _, .cons h p => .cons (Classical.choose h.2) (Classical.choose_spec h.2).2 (lift p)

theorem lift_support {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    (lift G p).support = p.support := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [lift, CombOpt.SpanningTree.Graph.Walk.support, ih]

theorem lift_edges_map {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    (lift G p).edges.map G.ends = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp [lift, CombOpt.SpanningTree.Graph.Walk.edges, ih, (Classical.choose_spec h.2).2]

theorem lift_edges_mem {F : Finset E} {u v : V} (p : (simpleOf G F).Walk u v) :
    ∀ e ∈ (lift G p).edges, e ∈ F := by
  induction p with
  | nil => simp [lift, CombOpt.SpanningTree.Graph.Walk.edges]
  | cons h p ih =>
    intro e he
    simp only [lift, CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact (Classical.choose_spec h.2).1
    · exact ih e he

theorem acyclic {F : Finset E} (hfor : G.IsForest F) : (simpleOf G F).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hpath, hnot⟩ := hc
    set e := Classical.choose hadj.2 with he_def
    have hspec : e ∈ F ∧ G.ends e = s(v, w) := Classical.choose_spec hadj.2
    apply hfor
    refine ⟨v, .cons e hspec.2 (lift G p), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.nodup_cons]
      refine ⟨fun hmem => hnot ?_, ?_⟩
      · rw [← lift_edges_map G p, ← hspec.2]
        exact List.mem_map_of_mem hmem
      · apply List.Nodup.of_map G.ends
        rw [lift_edges_map]
        exact hpath.isTrail.edges_nodup
    · simp only [CombOpt.SpanningTree.Graph.Walk.support, lift_support]
      have hne : p.support ≠ [] := by simp
      rw [List.dropLast_cons_of_ne_nil hne, List.nodup_cons]
      have hsplit := List.dropLast_append_getLast hne
      rw [SimpleGraph.Walk.getLast_support] at hsplit
      have hnd := hpath.support_nodup
      rw [← hsplit, List.nodup_append] at hnd
      refine ⟨fun hmem => ?_, hnd.1⟩
      exact hnd.2.2 v hmem v (by simp) rfl
    · simp [CombOpt.SpanningTree.Graph.Walk.edges]
    · intro f hf
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hspec.1
      · exact lift_edges_mem G p f hf

theorem card_of_forest [Fintype V] [Nonempty V] {F : Finset E} (hF : G.SpanConnected F)
    (hfor : G.IsForest F) : F.card + 1 = Fintype.card V := by
  classical
  have hloop : ∀ e ∈ F, ∀ x, G.ends e ≠ s(x, x) := by
    intro e he x h
    apply hfor
    refine ⟨x, .cons e h (.nil x), ?_, ?_⟩
    · simp [CombOpt.SpanningTree.Graph.IsCircuit, CombOpt.SpanningTree.Graph.Walk.edges,
        CombOpt.SpanningTree.Graph.Walk.support]
    · simp [CombOpt.SpanningTree.Graph.Walk.edges, he]
  have hinj : Set.InjOn G.ends F := by
    intro e1 he1 e2 he2 heq
    by_contra hne
    generalize hz : G.ends e1 = z at heq
    induction z using Sym2.ind with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy; exact hloop e1 he1 x hz
      · apply hfor
        refine ⟨x, .cons e1 hz (.cons e2 (heq.symm.trans Sym2.eq_swap) (.nil x)), ?_, ?_⟩
        · simp [CombOpt.SpanningTree.Graph.IsCircuit, CombOpt.SpanningTree.Graph.Walk.edges,
            CombOpt.SpanningTree.Graph.Walk.support, hne, hxy]
        · simp [CombOpt.SpanningTree.Graph.Walk.edges, Finset.mem_coe.mp he1, Finset.mem_coe.mp he2]
  have hedges : (simpleOf G F).edgeFinset = F.image G.ends := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
      constructor
      · rintro ⟨-, e, he, h⟩; exact ⟨e, he, h⟩
      · rintro ⟨e, he, h⟩
        refine ⟨fun hxy => hloop e he x (hxy ▸ h), e, he, h⟩
  have htree : (simpleOf G F).IsTree :=
    ⟨SimpleGraph.Connected.mk (fun u v => let ⟨p, hp⟩ := hF u v; reach G p hp), acyclic G hfor⟩
  have h := htree.card_edgeFinset
  rwa [hedges, Finset.card_image_of_injOn hinj] at h


theorem start_mem {u v : V} (p : G.Walk u v) : u ∈ p.support := by
  cases p <;> simp [CombOpt.SpanningTree.Graph.Walk.support]

theorem end_mem {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  induction p with
  | nil v => simp [CombOpt.SpanningTree.Graph.Walk.support]
  | cons e h p ih => simp [CombOpt.SpanningTree.Graph.Walk.support, ih]

theorem ends_mem {u v : V} (p : G.Walk u v) {g : E} (hg : g ∈ p.edges) :
    ∀ x ∈ G.ends g, x ∈ p.support := by
  induction p with
  | nil v => simp [CombOpt.SpanningTree.Graph.Walk.edges] at hg
  | @cons x y z e h p ih =>
    intro t ht
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at hg
    simp only [CombOpt.SpanningTree.Graph.Walk.support, List.mem_cons]
    rcases hg with rfl | hg
    · rw [h, Sym2.mem_iff] at ht
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (start_mem G p)
    · exact Or.inr (ih hg t ht)

theorem split {x y : V} (p : G.Walk x y) (f : E) (hf : f ∈ p.edges) :
    ∃ (a b : V) (p1 : G.Walk x a) (p2 : G.Walk b y), G.ends f = s(a, b) ∧
      (∀ g, g ∈ p.edges ↔ g ∈ p1.edges ∨ g = f ∨ g ∈ p2.edges) ∧
      p.support = p1.support ++ p2.support := by
  induction p with
  | nil v => simp [CombOpt.SpanningTree.Graph.Walk.edges] at hf
  | @cons x x' y e h p ih =>
    by_cases hfe : f = e
    · subst hfe
      refine ⟨x, x', .nil x, p, h, fun g => ?_, ?_⟩
      · simp [CombOpt.SpanningTree.Graph.Walk.edges]
      · simp [CombOpt.SpanningTree.Graph.Walk.support]
    · have hf' : f ∈ p.edges := by
        simpa [CombOpt.SpanningTree.Graph.Walk.edges, hfe] using hf
      obtain ⟨a, b, p1, p2, hab, hed, hsup⟩ := ih hf'
      refine ⟨a, b, .cons e h p1, p2, hab, fun g => ?_, ?_⟩
      · simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons, hed]
        tauto
      · simp [CombOpt.SpanningTree.Graph.Walk.support, hsup]

end TreeExchangeAux

theorem tree_exchange_aux {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : CombOpt.SpanningTree.Graph V E)
    (T : Finset E) (hT : G.IsSpanningTree T) (e : E) (v w : V) (he : G.ends e = s(v, w))
    (heT : e ∉ T) (f : E)
    (hf : ∃ p : G.Walk v w, p.support.Nodup ∧ (∀ g ∈ p.edges, g ∈ T) ∧ f ∈ p.edges) :
    G.IsSpanningTree ((insert e T).erase f) := by
  obtain ⟨p, hnd, hpT, hfp⟩ := hf
  have : Nonempty V := ⟨v⟩
  have hfT : f ∈ T := hpT f hfp
  have hfe : f ≠ e := fun h => heT (h ▸ hfT)
  obtain ⟨a, b, p1, p2, hab, hed, hsup⟩ := TreeExchangeAux.split G p f hfp
  rw [hsup, List.nodup_append] at hnd
  have hf1 : f ∉ p1.edges := fun h =>
    hnd.2.2 b (TreeExchangeAux.ends_mem G p1 h b (by rw [hab]; exact Sym2.mem_mk_right a b))
      b (TreeExchangeAux.start_mem G p2) rfl
  have hf2 : f ∉ p2.edges := fun h =>
    hnd.2.2 a (TreeExchangeAux.end_mem G p1) a
      (TreeExchangeAux.ends_mem G p2 h a (by rw [hab]; exact Sym2.mem_mk_left a b)) rfl
  let q : G.Walk b a := TreeExchangeAux.app G p2
    (.cons e (he.trans Sym2.eq_swap) p1)
  have hq : ∀ g ∈ q.edges, g ∈ (insert e T).erase f := by
    intro g hg
    simp only [q, TreeExchangeAux.app_edges, CombOpt.SpanningTree.Graph.Walk.edges,
      List.mem_append, List.mem_cons] at hg
    rcases hg with hg | rfl | hg
    · exact Finset.mem_erase.mpr ⟨fun h => hf2 (h ▸ hg),
        Finset.mem_insert_of_mem (hpT g ((hed g).mpr (Or.inr (Or.inr hg))))⟩
    · exact Finset.mem_erase.mpr ⟨hfe.symm, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_erase.mpr ⟨fun h => hf1 (h ▸ hg),
        Finset.mem_insert_of_mem (hpT g ((hed g).mpr (Or.inl hg)))⟩
  have hconn : G.SpanConnected ((insert e T).erase f) := fun u u' => by
    obtain ⟨r, hr⟩ := hT.1 u u'
    exact TreeExchangeAux.reroute G hab q hq r (fun g hg => Finset.mem_insert_of_mem (hr g hg))
  have hcardT := TreeExchangeAux.card_of_forest G hT.1 hT.2
  have hcard : (((insert e T).erase f).card : ℤ) = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hfT), Finset.card_insert_of_notMem heT]
    omega
  exact ⟨hconn, TreeExchangeAux.forest_of_card G hconn hcard⟩

namespace CutPropertyAux

open CombOpt.SpanningTree

variable {V E : Type*} (G : CombOpt.SpanningTree.Graph V E)

theorem walk_cross [Fintype E] (A : Finset V) :
    ∀ {u w : V} (p : G.Walk u w), u ∈ A → w ∉ A → ∃ e ∈ p.edges, e ∈ G.cut A := by
  intro u w p
  induction p with
  | nil v => intro h1 h2; exact absurd h1 h2
  | @cons x y z e h p ih =>
    intro hx hz
    by_cases hy : y ∈ A
    · obtain ⟨f, hf, hfc⟩ := ih hy hz
      exact ⟨f, by simp [Graph.Walk.edges, hf], hfc⟩
    · refine ⟨e, by simp [Graph.Walk.edges], ?_⟩
      classical
      simp only [Graph.cut, Finset.mem_filter, Finset.mem_univ, true_and, h]
      exact ⟨⟨x, Sym2.mem_mk_left x y, hx⟩, ⟨y, Sym2.mem_mk_right x y, hy⟩⟩

theorem drop_until {w : V} : ∀ {y : V} (q : G.Walk y w) {u : V}, u ∈ q.support →
    ∃ q' : G.Walk u w, q'.support.Sublist q.support ∧ ∀ g ∈ q'.edges, g ∈ q.edges := by
  intro y q
  induction q with
  | nil y =>
    intro u hu
    simp only [Graph.Walk.support, List.mem_singleton] at hu
    subst hu
    exact ⟨.nil u, List.Sublist.refl _, fun g hg => hg⟩
  | @cons y z w' e h q ih =>
    intro u hu
    by_cases huy : u = y
    · subst huy
      exact ⟨.cons e h q, List.Sublist.refl _, fun g hg => hg⟩
    · simp only [Graph.Walk.support, List.mem_cons, huy, false_or] at hu
      obtain ⟨q', hs, he⟩ := ih hu
      refine ⟨q', hs.cons _, fun g hg => ?_⟩
      simp [Graph.Walk.edges, he g hg]

theorem bypass {u v : V} (p : G.Walk u v) :
    ∃ p' : G.Walk u v, p'.support.Nodup ∧ ∀ g ∈ p'.edges, g ∈ p.edges := by
  induction p with
  | nil v => exact ⟨.nil v, by simp [Graph.Walk.support], fun g hg => hg⟩
  | @cons u x v e h p ih =>
    obtain ⟨p'', hnd, hed⟩ := ih
    by_cases hu : u ∈ p''.support
    · obtain ⟨q', hs, he⟩ := drop_until G p'' hu
      exact ⟨q', hs.nodup hnd, fun g hg => by simp [Graph.Walk.edges, hed g (he g hg)]⟩
    · refine ⟨.cons e h p'', ?_, fun g hg => ?_⟩
      · simp only [Graph.Walk.support, List.nodup_cons]
        exact ⟨hu, hnd⟩
      · simp only [Graph.Walk.edges, List.mem_cons] at hg ⊢
        rcases hg with rfl | hg
        · exact Or.inl rfl
        · exact Or.inr (hed g hg)

end CutPropertyAux

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : CombOpt.SpanningTree.Graph V E)
    (c : E → ℝ) (B : Finset E) (hB : ∃ T : Finset E, G.IsMST c T ∧ B ⊆ T) (e : E)
    (he : ∃ A : Finset V, e ∈ G.cut A ∧ (∀ f ∈ G.cut A, c e ≤ c f) ∧ Disjoint (G.cut A) B) :
    ∃ T : Finset E, G.IsMST c T ∧ insert e B ⊆ T := by
  classical
  obtain ⟨T, ⟨hT, hmin⟩, hBT⟩ := hB
  obtain ⟨A, heA, hcmin, hdisj⟩ := he
  by_cases heT : e ∈ T
  · exact ⟨T, ⟨hT, hmin⟩, Finset.insert_subset heT hBT⟩
  have heA' := heA
  simp only [CombOpt.SpanningTree.Graph.cut, Finset.mem_filter, Finset.mem_univ,
    true_and] at heA'
  obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩ := heA'
  have hab : a ≠ b := fun h => hbA (h ▸ haA)
  have hends : G.ends e = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
  obtain ⟨r, hr⟩ := hT.1 a b
  obtain ⟨p, hnd, hpr⟩ := CutPropertyAux.bypass G r
  have hpT : ∀ g ∈ p.edges, g ∈ T := fun g hg => hr g (hpr g hg)
  obtain ⟨f, hfp, hfcut⟩ := CutPropertyAux.walk_cross G A p haA hbA
  have hfT : f ∈ T := hpT f hfp
  have hfB : f ∉ B := Finset.disjoint_left.mp hdisj hfcut
  have hef : e ≠ f := fun h => heT (h ▸ hfT)
  have hT' := tree_exchange_aux G T hT e a b hends heT f ⟨p, hnd, hpT, hfp⟩
  have hcost : ∑ g ∈ (insert e T).erase f, c g ≤ ∑ g ∈ T, c g := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_insert_of_mem hfT), Finset.sum_insert heT]
    linarith [hcmin f hfcut]
  refine ⟨(insert e T).erase f, ⟨hT', fun T'' hT'' => hcost.trans (hmin T'' hT'')⟩, ?_⟩
  intro g hg
  rw [Finset.mem_insert] at hg
  rcases hg with rfl | hg
  · exact Finset.mem_erase.mpr ⟨hef, Finset.mem_insert_self _ _⟩
  · exact Finset.mem_erase.mpr ⟨fun h => hfB (h ▸ hg), Finset.mem_insert_of_mem (hBT hg)⟩
