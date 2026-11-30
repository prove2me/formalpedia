-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:53:29.613531+00:00
-- url     : https://prove2.me/submissions/16c94c70-f688-4692-ae3e-7299ea011a92

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace C41

variable {n m : ℕ}

lemma ite_inst {α : Type} {c : Prop} (i1 i2 : Decidable c) (a b : α) :
    @ite α c i1 a b = @ite α c i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

lemma iteF {α : Type} (i : Decidable False) (a b : α) : @ite α False i a b = b := by
  cases i with
  | isFalse _ => rfl
  | isTrue h => exact h.elim

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

section
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
  (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
include hg

lemma bal_s (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma bal_y (e : Fin m) :
    ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) =
      ∑ v : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = v.val then
        g (.inl v, .inr (.inl e)) else 0) := by
  have h := hg.2.2 (.inr (.inl e))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [sub_eq_zero] at h
  convert h.symm using 2
  all_goals first | exact ite_inst _ _ _ _ | exact Finset.univ_eq_attach T

lemma bal_t (f : {f : Fin m // f ∈ T}) :
    ∑ e : Fin m, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) = 1 := by
  have h := hg.2.2 (.inr (.inr f))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  convert h using 3
  exact ite_inst _ _ _ _

end

lemma undir_symm (G : Graph n m) (T : Finset (Fin m)) {u v : Fin n}
    (h : UndirectedReach G T u v) : UndirectedReach G T v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    obtain ⟨e, he, h'⟩ := hyz
    exact Relation.ReflTransGen.head ⟨e, he, h'.symm⟩ ih

lemma undir_mono (G : Graph n m) {T T' : Finset (Fin m)} (hTT : T ⊆ T') {u v : Fin n}
    (h : UndirectedReach G T u v) : UndirectedReach G T' u v := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    obtain ⟨e, he, h'⟩ := hyz
    exact Relation.ReflTransGen.tail ih ⟨e, hTT he, h'⟩

lemma undir_arc (G : Graph n m) (T : Finset (Fin m)) {e : Fin m} (he : e ∈ T) :
    UndirectedReach G T (G.tail e) (G.head e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

section tree
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
include hT

lemma tree_reach (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_parent (v : Fin n) (hv : v ≠ r) : ∃! a, a ∈ T ∧ G.head a = v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.inDeg_one v (by rw [hV]; exact Finset.mem_univ _) (by rw [hr]; exact hv)
  rw [hA] at this; exact this

lemma tree_root (a : Fin m) (ha : a ∈ T) : G.head a ≠ r := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  rw [← hr]; exact A.root_inDeg a (by rw [hA]; exact ha)

lemma tree_enters (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  exact key v (tree_reach G r T hT v) hv

lemma inside_conn (S : Finset (Fin n)) (hr : r ∉ S) (a0 : Fin m)
    (huniq : ∀ a ∈ T, G.tail a ∉ S → G.head a ∈ S → a = a0) (u : Fin n) (hu : u ∈ S) :
    UndirectedReach G (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)) (G.head a0) u := by
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → UndirectedReach G (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S))
        (G.head a0) x := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · apply Relation.ReflTransGen.tail (ih hy)
        refine ⟨a, ?_, Or.inl ⟨h1, h2⟩⟩
        simp only [Finset.mem_filter]
        exact ⟨ha, h1 ▸ hy, h2 ▸ hz⟩
      · have := huniq a ha (h1 ▸ hy) (h2 ▸ hz)
        subst this
        first | exact Relation.ReflTransGen.refl | (rw [← h2]; exact Relation.ReflTransGen.refl)
  exact key u (tree_reach G r T hT u) hu

lemma path_inside (S : Finset (Fin n)) (hr : r ∉ S) (a0 : Fin m)
    (huniq : ∀ a ∈ T, G.tail a ∉ S → G.head a ∈ S → a = a0) (e : Fin m)
    (ht : G.tail e ∈ S) (hh : G.head e ∈ S) (f : Fin m) (hf : f ∈ pathEdges G T e) :
    G.tail f ∈ S ∧ G.head f ∈ S := by
  unfold pathEdges at hf
  simp only [Finset.mem_filter] at hf
  obtain ⟨hfT, hnot⟩ := hf
  by_contra hc
  apply hnot
  have h1 := inside_conn G r T hT S hr a0 huniq _ ht
  have h2 := inside_conn G r T hT S hr a0 huniq _ hh
  have hsub : T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S) ⊆ T.erase f := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    refine ⟨?_, hx.1⟩
    rintro rfl; exact hc hx.2
  exact undir_mono G hsub (Relation.ReflTransGen.trans (undir_symm G _ h1) h2)

end tree

end C41

open C41 in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) :
    ∀ S, IsRootedCut r S →
      2 ≤ cutWeight G (fun e => incidence T e + warmProjection G r T g e) S := by
  intro S hS
  have hr : r ∉ S := hS.2
  set P := warmProjection G r T g with hP
  have hP0 : ∀ e, 0 ≤ P e := by
    intro e; rw [hP]; unfold warmProjection; split_ifs
    · exact hg.1 _
    · exact le_refl _
  unfold cutWeight
  rw [Finset.sum_add_distrib]
  have hinc : ∑ e ∈ G.enteringArcs S, incidence T e = ((T ∩ G.enteringArcs S).card : ℝ) := by
    unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  rw [hinc]
  have hTS : T ⊆ G.arcs := by
    obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

  obtain ⟨a0, ha0T, ha0t, ha0h⟩ := tree_enters G r T hT S hS
  have ha0 : a0 ∈ T ∩ G.enteringArcs S := by
    simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter]
    exact ⟨ha0T, hTS ha0T, ha0t, ha0h⟩
  by_cases hk : 2 ≤ (T ∩ G.enteringArcs S).card
  · have : (2 : ℝ) ≤ ((T ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast hk
    have : 0 ≤ ∑ e ∈ G.enteringArcs S, P e := Finset.sum_nonneg (fun e _ => hP0 e)
    linarith
  have hk1 : (T ∩ G.enteringArcs S).card = 1 := by
    have := Finset.card_pos.2 ⟨a0, ha0⟩; omega
  rw [hk1]
  have huniq : ∀ a ∈ T, G.tail a ∉ S → G.head a ∈ S → a = a0 := by
    intro a ha h1 h2
    have hmem : a ∈ T ∩ G.enteringArcs S := by
      simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter]
      exact ⟨ha, hTS ha, h1, h2⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hk1
    rw [hx] at hmem ha0
    rw [Finset.mem_singleton] at hmem ha0
    rw [hmem, ha0]

  have hin : ∑ e ∈ G.arcs.filter (fun e => G.head e ∈ S), P e = (S.card : ℝ) := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (s := G.arcs) (t := Finset.univ) (g := G.head)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl
      intro v hv
      have hvr : v ≠ r := fun h => hr (h ▸ hv)
      have := bal_s G r T q g hg ⟨v, hvr⟩
      simp only at this
      rw [Nat.cast_one, ← this]
      apply Finset.sum_congr rfl
      intro e he
      simp only [Finset.mem_filter] at he
      rw [if_pos (he.2 ▸ hv), hP]
      unfold warmProjection
      rw [dif_pos (he.2 ▸ hvr)]
      congr 3
      exact Subtype.ext he.2
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro e he
      simp only [Finset.mem_filter] at he
      rw [if_neg (he.2 ▸ hv)]

  have hsplit : ∑ e ∈ G.arcs.filter (fun e => G.head e ∈ S), P e =
      ∑ e ∈ G.enteringArcs S, P e +
        ∑ e ∈ G.arcs.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S), P e := by
    unfold Digraph.enteringArcs
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1

  set TS := T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S) with hTSdef
  have hinside : ∑ e ∈ G.arcs.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S), P e
      ≤ (TS.card : ℝ) := by

    have step1 : ∀ e ∈ G.arcs.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S),
        P e = ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
          g (.inr (.inl e), .inr (.inr f)) else 0) := by
      intro e he
      simp only [Finset.mem_filter] at he
      have hhr : G.head e ≠ r := fun h => hr (h ▸ he.2.2)
      rw [bal_y G r T q g hg e]
      rw [Finset.sum_eq_single ⟨G.head e, hhr⟩]
      · rw [if_pos ⟨he.1, rfl⟩, hP]; unfold warmProjection; rw [dif_pos hhr]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨_, h2⟩; exact hb (Subtype.ext h2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl step1]
    have step2 : ∀ e ∈ G.arcs.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S),
        (∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
          g (.inr (.inl e), .inr (.inr f)) else 0)) =
        ∑ f ∈ Finset.univ.filter (fun f : {f : Fin m // f ∈ T} => f.val ∈ TS),
          (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
            g (.inr (.inl e), .inr (.inr f)) else 0) := by
      intro e he
      simp only [Finset.mem_filter] at he
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hp : e ∈ G.arcs ∧ f.val ∈ pathEdges G T e
      · have := path_inside G r T hT S hr a0 huniq e he.2.1 he.2.2 f.val hp.2
        have hmem : f.val ∈ TS := by rw [hTSdef, Finset.mem_filter]; exact ⟨f.2, this⟩
        rw [if_pos hmem]
      · simp [hp]
    rw [Finset.sum_congr rfl step2]
    have hnn : ∀ e f, 0 ≤ (if e ∈ G.arcs ∧ (f : {f : Fin m // f ∈ T}).val ∈ pathEdges G T e then
          g (.inr (.inl e), .inr (.inr f)) else 0) := by
      intro e f; split_ifs
      · exact hg.1 _
      · exact le_refl _
    calc _ ≤ ∑ e : Fin m, ∑ f ∈ Finset.univ.filter (fun f : {f : Fin m // f ∈ T} => f.val ∈ TS),
          (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
            g (.inr (.inl e), .inr (.inr f)) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro e _ _; exact Finset.sum_nonneg (fun f _ => hnn e f)
      _ = ∑ f ∈ Finset.univ.filter (fun f : {f : Fin m // f ∈ T} => f.val ∈ TS), (1 : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro f _
          exact bal_t G r T q g hg f
      _ = (TS.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          congr 1
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx
            exact ⟨⟨x, (Finset.mem_filter.1 hx).1⟩, hx, rfl⟩

  have hcount : TS.card + 1 = S.card := by
    have hall : (T.filter (fun f => G.head f ∈ S)).card = S.card := by
      apply Finset.card_bij (fun f _ => G.head f)
      · intro f hf; exact (Finset.mem_filter.1 hf).2
      · intro f1 h1 f2 h2 heq
        simp only [Finset.mem_filter] at h1 h2
        have hv : G.head f1 ≠ r := tree_root G r T hT f1 h1.1
        obtain ⟨a, _, hu⟩ := tree_parent G r T hT (G.head f1) hv
        exact (hu f1 ⟨h1.1, rfl⟩).trans (hu f2 ⟨h2.1, heq.symm⟩).symm
      · intro v hv
        have hvr : v ≠ r := fun h => hr (h ▸ hv)
        obtain ⟨a, ⟨haT, hah⟩, _⟩ := tree_parent G r T hT v hvr
        exact ⟨a, Finset.mem_filter.2 ⟨haT, hah ▸ hv⟩, hah⟩
    have hdisj : T.filter (fun f => G.head f ∈ S) = TS ∪ {a0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, hTSdef]
      constructor
      · rintro ⟨hf, hh⟩
        by_cases ht : G.tail f ∈ S
        · exact Or.inl ⟨hf, ht, hh⟩
        · exact Or.inr (huniq f hf ht hh)
      · rintro (⟨hf, _, hh⟩ | rfl)
        · exact ⟨hf, hh⟩
        · exact ⟨ha0T, ha0h⟩
    rw [← hall, hdisj, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right, hTSdef, Finset.mem_filter]
      intro h; exact ha0t h.2.1
  have hcR : (TS.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcount
  push_cast
  linarith
