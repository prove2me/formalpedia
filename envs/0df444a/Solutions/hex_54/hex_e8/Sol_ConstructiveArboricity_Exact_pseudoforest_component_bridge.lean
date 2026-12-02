-- Prove2me | solution 1 for ConstructiveArboricity.Exact.pseudoforest_component_bridge
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:57:20.00736+00:00
-- url     : https://prove2.me/submissions/dea872bd-596a-4da8-90d5-f1817f231352

import Mathlib
import Definitions.hex_f8.hex_b4.Def_ConstructiveArboricity_Exact_Graph

open Classical

namespace SolCA
open ConstructiveArboricity.Exact SimpleGraph

variable (G : Graph)

noncomputable def eInF (T : Set (Fin G.m)) (W : Set (Fin G.n)) : ℕ :=
  (Finset.univ.filter (fun e => e ∈ T ∧ (G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W)).card

variable {G}

lemma onEdges_adj {T : Set (Fin G.m)} {u v : Fin G.n} :
    (G.onEdges T).Adj u v ↔ ∃ e ∈ T, ((G.ends e).1 = u ∧ (G.ends e).2 = v) ∨
      ((G.ends e).1 = v ∧ (G.ends e).2 = u) := by
  unfold Graph.onEdges
  rw [fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, -⟩
    rw [Graph.edge, Sym2.eq_iff] at h; exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    have hl := G.noLoops e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact ⟨⟨e, he, rfl⟩, hl⟩
    · subst h1; subst h2
      exact ⟨⟨e, he, Sym2.eq_swap⟩, fun h => hl h.symm⟩

lemma ends_adj {T : Set (Fin G.m)} {e : Fin G.m} (he : e ∈ T) :
    (G.onEdges T).Adj (G.ends e).1 (G.ends e).2 :=
  onEdges_adj.2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma ends_eq {e e' : Fin G.m} (h1 : (G.ends e).1 = (G.ends e').1)
    (h2 : (G.ends e).2 = (G.ends e').2) : e = e' := by
  apply G.simple; simp only [h1, h2]

lemma ends_eq' {e e' : Fin G.m} (h1 : (G.ends e).1 = (G.ends e').2)
    (h2 : (G.ends e).2 = (G.ends e').1) : e = e' := by
  apply G.simple; simp only [h1, h2]; exact Sym2.eq_swap

lemma pairs_card (S : Set (Fin G.m)) (s : Finset (Fin G.n))
    {inst : DecidablePred (fun p : Fin G.n × Fin G.n => (G.onEdges S).Adj p.1 p.2)} :
    (@Finset.filter _ (fun p => (G.onEdges S).Adj p.1 p.2) inst
      (s ×ˢ s)).card = 2 * eInF G S ↑s := by
  set A := Finset.univ.filter
    (fun e => e ∈ S ∧ (G.ends e).1 ∈ (↑s : Set (Fin G.n)) ∧ (G.ends e).2 ∈ (↑s : Set (Fin G.n)))
  let g : Fin G.m × Bool → Fin G.n × Fin G.n := fun q =>
    if q.2 then ((G.ends q.1).1, (G.ends q.1).2) else ((G.ends q.1).2, (G.ends q.1).1)
  have hg : Function.Injective g := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    have hl := G.noLoops e
    cases b <;> cases b' <;> simp only [g, Prod.mk.injEq, Bool.false_eq_true, if_false,
      if_true] at h
    · rw [ends_eq h.2 h.1]
    · have := ends_eq' h.2 h.1; subst this
      exact absurd h.2 hl
    · have := ends_eq' h.1 h.2; subst this
      exact absurd h.1 hl
    · rw [ends_eq h.1 h.2]
  have hset : @Finset.filter _ (fun p => (G.onEdges S).Adj p.1 p.2) inst
      (s ×ˢ s) = (A ×ˢ (Finset.univ : Finset Bool)).image g := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, onEdges_adj, A,
      Finset.mem_univ, true_and, and_true, Finset.mem_coe, Prod.exists]
    constructor
    · rintro ⟨⟨hu, hv⟩, e, he, h | h⟩
      · refine ⟨e, true, ⟨he, h.1 ▸ hu, h.2 ▸ hv⟩, ?_⟩
        simp [g, ← h.1, ← h.2]
      · refine ⟨e, false, ⟨he, h.1 ▸ hv, h.2 ▸ hu⟩, ?_⟩
        simp [g, ← h.1, ← h.2]
    · rintro ⟨e, b, ⟨he, h1, h2⟩, hb⟩
      cases b <;> simp only [g, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb
      · exact ⟨⟨h2, h1⟩, e, he, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨h1, h2⟩, e, he, Or.inl ⟨rfl, rfl⟩⟩
  rw [hset, Finset.card_image_of_injective _ hg, Finset.card_product]
  simp [eInF, A, mul_comm]

lemma isPF_iff (S : Set (Fin G.m)) :
    G.IsPseudoforest S ↔ ∀ s : Finset (Fin G.n), eInF G S ↑s ≤ s.card := by
  unfold Graph.IsPseudoforest MalleableSched.IsPseudoforestGraph
  constructor <;> intro h s <;> have := h s
  · rw [pairs_card] at this; omega
  · rw [pairs_card]; omega


lemma onEdges_mono {T T' : Set (Fin G.m)} (h : T ⊆ T') : G.onEdges T ≤ G.onEdges T' := by
  intro u v huv
  obtain ⟨e, he, hh⟩ := onEdges_adj.1 huv
  exact onEdges_adj.2 ⟨e, h he, hh⟩

lemma card_induce (T : Set (Fin G.m)) (W : Set (Fin G.n)) :
    Nat.card ((G.onEdges T).induce W).edgeSet = eInF G T W := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  symm
  unfold eInF
  apply Finset.card_bij (fun e he => s((⟨(G.ends e).1, (Finset.mem_filter.1 he).2.2.1⟩ : W),
      ⟨(G.ends e).2, (Finset.mem_filter.1 he).2.2.2⟩))
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet]
    simp only [comap_adj, Function.Embedding.subtype_apply]
    exact ends_adj (Finset.mem_filter.1 he).2.1
  · intro e he e' he' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ends_eq (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · exact ends_eq' (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  · intro z hz
    induction z using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hz
      simp only [comap_adj, Function.Embedding.subtype_apply] at hz
      obtain ⟨e, he, h | h⟩ := onEdges_adj.1 hz
      · refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he, h.1 ▸ a.2, h.2 ▸ b.2⟩, ?_⟩
        rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
      · refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he, h.1 ▸ b.2, h.2 ▸ a.2⟩, ?_⟩
        rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

lemma forest_count {T : Set (Fin G.m)} (hT : (G.onEdges T).IsAcyclic) (W : Set (Fin G.n))
    (hW : W.Nonempty) : eInF G T W + 1 ≤ Nat.card W := by
  rw [← card_induce]
  have hA := hT.induce W
  have : Nonempty W := hW.to_subtype
  obtain ⟨T0, hle, -, htree⟩ :=
    (connected_top (V := W)).exists_isTree_le_of_le_of_isAcyclic le_top hA
  have := (isTree_iff_connected_and_card.1 htree).2
  rw [← this]
  gcongr
  exact Nat.card_mono (Set.toFinite _) (edgeSet_mono hle)

lemma conn_count {T : Set (Fin G.m)} (W : Set (Fin G.n)) (hW : W.Nonempty)
    (hreach : ∀ x ∈ W, ∀ y ∈ W, (G.onEdges T).Reachable x y)
    (hclosed : ∀ x y, x ∈ W → (G.onEdges T).Reachable x y → y ∈ W) :
    Nat.card W ≤ eInF G T W + 1 := by
  obtain ⟨w0, hw0⟩ := hW
  set D := (G.onEdges T).connectedComponentMk w0
  have hD : D.supp = W := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · intro h; exact hclosed w0 y hw0 h.symm
    · intro h; exact hreach y h w0 hw0
  have hconn : ((G.onEdges T).induce W).Connected := by
    rw [← hD]; exact (ConnectedComponent.maximal_connected_induce_supp D).1
  rw [← card_induce]
  exact hconn.card_vert_le_card_edgeSet_add_one

lemma exists_nonbridge {T : Set (Fin G.m)} (h : ¬ (G.onEdges T).IsAcyclic) :
    ∃ e ∈ T, ∀ x y, (G.onEdges T).Reachable x y → (G.onEdges (T \ {e})).Reachable x y := by
  rw [isAcyclic_iff_forall_isBridge] at h
  push Not at h
  obtain ⟨z, hz, hnb⟩ := h
  have hz' := hz
  unfold Graph.onEdges at hz'
  rw [edgeSet_fromEdgeSet] at hz'
  obtain ⟨⟨e, he, rfl⟩, -⟩ := hz'
  refine ⟨e, he, ?_⟩
  have R0 : (G.onEdges (T \ {e})).Reachable (G.ends e).1 (G.ends e).2 := by
    have : ¬ ¬ ((G.onEdges T).deleteEdges {G.edge e}).Reachable (G.ends e).1 (G.ends e).2 := hnb
    refine (not_not.1 this).mono ?_
    intro a b hab
    rw [deleteEdges_adj] at hab
    obtain ⟨e', he', hh⟩ := onEdges_adj.1 hab.1
    refine onEdges_adj.2 ⟨e', ⟨he', ?_⟩, hh⟩
    rintro rfl
    apply hab.2
    simp only [Set.mem_singleton_iff, Graph.edge]
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Sym2.eq_swap
  intro x y ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    refine Reachable.trans ?_ ih
    obtain ⟨e', he', hh⟩ := onEdges_adj.1 hadj
    by_cases hee : e' = e
    · subst hee
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact R0
      · rw [← h1, ← h2]; exact R0.symm
    · exact ((onEdges_adj (T := T \ {e})).2 ⟨e', ⟨he', hee⟩, hh⟩).reachable

lemma reach_sub_of_comp {S : Set (Fin G.m)} (C : (G.onEdges S).ConnectedComponent)
    {x y : Fin G.n} (hx : x ∈ C.supp) (h : (G.onEdges S).Reachable x y) :
    (G.onEdges (S ∩ G.edgesIn C.supp)).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    have hb : b ∈ C.supp := (C.mem_supp_congr_adj hadj).1 hx
    refine Reachable.trans ?_ (ih hb)
    obtain ⟨e, he, hh⟩ := onEdges_adj.1 hadj
    refine ((onEdges_adj (T := S ∩ G.edgesIn C.supp)).2 ⟨e, ⟨he, ?_⟩, hh⟩).reachable
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hx, h2 ▸ hb⟩
    · exact ⟨h1 ▸ hb, h2 ▸ hx⟩


lemma comp_of_pf {S : Set (Fin G.m)} (hP : ∀ s : Finset (Fin G.n), eInF G S ↑s ≤ s.card)
    (C : (G.onEdges S).ConnectedComponent) :
    ∃ R : Finset (Fin G.m), R.card ≤ 1 ∧ (↑R : Set (Fin G.m)) ⊆ S ∩ G.edgesIn C.supp ∧
      G.IsForest ((S ∩ G.edgesIn C.supp) \ ↑R) := by
  set W := C.supp with hWdef
  set E := S ∩ G.edgesIn W with hEdef
  have hWne : W.Nonempty := ⟨C.out, by rw [hWdef, ConnectedComponent.mem_supp_iff]; exact C.out_eq⟩
  have hEW : eInF G E W ≤ Nat.card W := by
    have := hP W.toFinset
    rw [Set.coe_toFinset] at this
    rw [Nat.card_eq_card_toFinset]
    refine le_trans (Finset.card_le_card ?_) this
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1.1, he.2⟩
  have hreachE : ∀ x ∈ W, ∀ y ∈ W, (G.onEdges E).Reachable x y := fun x hx y hy =>
    reach_sub_of_comp C hx (C.reachable_of_mem_supp hx hy)
  have hclosed : ∀ T ⊆ E, ∀ x y, x ∈ W → (G.onEdges T).Reachable x y → y ∈ W := by
    intro T hT x y hx h
    have h' : (G.onEdges S).Reachable x y :=
      h.mono (onEdges_mono (hT.trans Set.inter_subset_left))
    rw [hWdef, ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx]; exact (ConnectedComponent.eq.2 h').symm
  by_cases hA : (G.onEdges E).IsAcyclic
  · exact ⟨∅, by simp, by simp, by simpa [Graph.IsForest] using hA⟩
  obtain ⟨e, heE, he⟩ := exists_nonbridge hA
  by_cases hA1 : (G.onEdges (E \ {e})).IsAcyclic
  · exact ⟨{e}, by simp, by simpa using heE, by simpa [Graph.IsForest] using hA1⟩
  exfalso
  obtain ⟨e', he'E, he'⟩ := exists_nonbridge hA1
  have hc := conn_count (T := (E \ {e}) \ {e'}) W hWne
    (fun x hx y hy => he' x y (he x y (hreachE x hx y hy)))
    (hclosed _ (Set.sdiff_subset.trans Set.sdiff_subset))
  have hne : e' ≠ e := he'E.2
  have hcount : eInF G ((E \ {e}) \ {e'}) W + 2 ≤ eInF G E W := by
    set F2 := Finset.univ.filter
      (fun x => x ∈ (E \ {e}) \ {e'} ∧ (G.ends x).1 ∈ W ∧ (G.ends x).2 ∈ W)
    set FE := Finset.univ.filter (fun x => x ∈ E ∧ (G.ends x).1 ∈ W ∧ (G.ends x).2 ∈ W)
    have hF2 : eInF G ((E \ {e}) \ {e'}) W = F2.card := by
      unfold eInF; exact congrArg Finset.card (Finset.ext fun x => by simp only [F2, Finset.mem_filter])
    have hFE : eInF G E W = FE.card := by
      unfold eInF; exact congrArg Finset.card (Finset.ext fun x => by simp only [FE, Finset.mem_filter])
    rw [hF2, hFE]
    have h1 : e' ∉ F2 := by simp [F2]
    have h2 : e ∉ insert e' F2 := by simp [F2, Ne.symm hne]
    have hsub : insert e (insert e' F2) ⊆ FE := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert] at hx
      simp only [FE, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | hx
      · exact ⟨heE, heE.2.1, heE.2.2⟩
      · have h' : x ∈ E := he'E.1
        exact ⟨h', h'.2.1, h'.2.2⟩
      · simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨hx.1.1.1, hx.2⟩
    calc F2.card + 2 = (insert e (insert e' F2)).card := by
          rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
      _ ≤ _ := Finset.card_le_card hsub
  omega

lemma pf_of_comp {S : Set (Fin G.m)} (hC : G.ComponentPseudoforest S) (s : Finset (Fin G.n)) :
    eInF G S ↑s ≤ s.card := by
  let mk := (G.onEdges S).connectedComponentMk
  set A := Finset.univ.filter
    (fun e => e ∈ S ∧ (G.ends e).1 ∈ (↑s : Set (Fin G.n)) ∧ (G.ends e).2 ∈ (↑s : Set (Fin G.n)))
  have h1 : eInF G S ↑s = ∑ C, (A.filter (fun e => mk (G.ends e).1 = C)).card :=
    by
      have hA : eInF G S ↑s = A.card := by
        unfold eInF; exact congrArg Finset.card (Finset.ext fun x => by simp only [A, Finset.mem_filter])
      rw [hA]
      exact Finset.card_eq_sum_card_fiberwise (f := fun e => mk (G.ends e).1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
  have h2 : s.card = ∑ C, (s.filter (fun v => mk v = C)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [h1, h2]
  refine Finset.sum_le_sum fun C _ => ?_
  obtain ⟨R, hR1, -, hRf⟩ := hC C
  set t := s.filter (fun v => mk v = C)
  set F := A.filter (fun e => mk (G.ends e).1 = C)
  by_cases hF : F = ∅
  · simp [hF]
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hF
  have htne : (↑t : Set (Fin G.n)).Nonempty := by
    refine ⟨(G.ends e0).1, ?_⟩
    simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at he0
    simp only [t, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨he0.1.2.1, he0.2⟩
  have hfc := forest_count hRf (↑t) htne
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hfc
  set B := Finset.univ.filter (fun e => e ∈ (S ∩ G.edgesIn C.supp) \ ↑R ∧
    (G.ends e).1 ∈ (↑t : Set (Fin G.n)) ∧ (G.ends e).2 ∈ (↑t : Set (Fin G.n)))
  have hsub : F ⊆ B ∪ R := by
    intro e he
    simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at he
    obtain ⟨⟨heS, hs1, hs2⟩, hC1⟩ := he
    have hC2 : mk (G.ends e).2 = C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj (ends_adj heS)).symm.trans hC1
    by_cases hR : e ∈ R
    · exact Finset.mem_union_right _ hR
    · apply Finset.mem_union_left
      simp only [B, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Finset.mem_coe]
      refine ⟨⟨⟨heS, ?_, ?_⟩, hR⟩, ⟨hs1, hC1⟩, ⟨hs2, hC2⟩⟩
      · exact (ConnectedComponent.mem_supp_iff _ _).2 hC1
      · exact (ConnectedComponent.mem_supp_iff _ _).2 hC2
  have hB : eInF G ((S ∩ G.edgesIn C.supp) \ ↑R) ↑t = B.card := by
    unfold eInF; exact congrArg Finset.card (Finset.ext fun x => by simp only [B, Finset.mem_filter])
  calc F.card ≤ (B ∪ R).card := Finset.card_le_card hsub
    _ ≤ B.card + R.card := Finset.card_union_le _ _
    _ ≤ t.card := by omega

end SolCA

theorem solution (G : ConstructiveArboricity.Exact.Graph) (S : Set (Fin G.m)) :
    G.IsPseudoforest S ↔ G.ComponentPseudoforest S := by
  rw [SolCA.isPF_iff]
  exact ⟨fun h C => SolCA.comp_of_pf h C, fun h s => SolCA.pf_of_comp h s⟩
