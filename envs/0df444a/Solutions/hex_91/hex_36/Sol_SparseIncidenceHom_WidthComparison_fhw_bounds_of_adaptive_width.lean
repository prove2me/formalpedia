-- Prove2me | solution 1 for SparseIncidenceHom.WidthComparison.fhw_bounds_of_adaptive_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:51:06.981103+00:00
-- url     : https://prove2.me/submissions/6566a157-6845-4a38-8b4e-1dce104e82c7

import Mathlib
import Definitions.hex_66.hex_43.Def_SparseIncidenceHom_WidthComparison_Separators
import Definitions.hex_92.hex_a2.Def_SparseIncidenceHom_Lanzinger_Rounding5

open Finset

noncomputable section

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

variable {V : Type} [Fintype V]

def encV (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

lemma encV_inj : Function.Injective (encV (V := V)) := by
  intro a b h
  exact (Fintype.equivFin V).injective (Fin.ext h)

lemma encV_lt (v : V) : encV v < Fintype.card V := (Fintype.equivFin V v).isLt

lemma exists_encV {n : ℕ} (h : n < Fintype.card V) : ∃ v : V, encV v = n :=
  ⟨(Fintype.equivFin V).symm ⟨n, h⟩, by simp [encV]⟩

def img (X : Set V) : Finset ℕ := (Finset.univ.filter (· ∈ X)).image encV

lemma mem_img {X : Set V} {n : ℕ} : n ∈ img X ↔ ∃ v ∈ X, encV v = n := by
  simp [img]

lemma encV_mem_img {X : Set V} {v : V} : encV v ∈ img X ↔ v ∈ X := by
  rw [mem_img]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [← encV_inj h]
  · intro h; exact ⟨v, h, rfl⟩

lemma img_mono {X Y : Set V} (h : X ⊆ Y) : img X ⊆ img Y := by
  intro n hn
  obtain ⟨v, hv, rfl⟩ := mem_img.1 hn
  exact encV_mem_img.2 (h hv)

lemma img_preimage {S : Finset ℕ} (hS : S ⊆ range (Fintype.card V)) :
    img {v : V | encV v ∈ S} = S := by
  ext n
  rw [mem_img]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 (hS hn))
    exact ⟨v, hn, rfl⟩

lemma sum_img (X : Set V) (w : ℕ → ℝ) :
    ∑ n ∈ img X, w n = ∑ v : V, if v ∈ X then w (encV v) else 0 := by
  rw [img, sum_image (fun a _ b _ h => encV_inj h), sum_filter]

variable (H : FiniteHypergraph V)

def encE (e : Edge H) : ℕ := (Fintype.equivFin (Edge H) e : ℕ)

lemma encE_inj : Function.Injective (encE H) := by
  intro a b h
  exact (Fintype.equivFin (Edge H)).injective (Fin.ext h)

lemma encE_lt (e : Edge H) : encE H e < Fintype.card (Edge H) :=
  (Fintype.equivFin (Edge H) e).isLt

lemma exists_encE {n : ℕ} (h : n < Fintype.card (Edge H)) : ∃ e : Edge H, encE H e = n :=
  ⟨(Fintype.equivFin (Edge H)).symm ⟨n, h⟩, by simp [encE]⟩

lemma sum_range_edges (g : ℕ → ℝ) :
    ∑ i ∈ range (Fintype.card (Edge H)), g i = ∑ e : Edge H, g (encE H e) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (Fintype.equivFin (Edge H)) (fun i => g i)).symm

def edgeOf (i : ℕ) : Finset ℕ :=
  if h : ∃ e : Edge H, encE H e = i then img h.choose.val else ∅

lemma edgeOf_encE (e : Edge H) : edgeOf H (encE H e) = img e.val := by
  have h : ∃ e' : Edge H, encE H e' = encE H e := ⟨e, rfl⟩
  rw [edgeOf, dif_pos h, encE_inj H h.choose_spec]

def toPaper : Paper.Hypergraph where
  vertices := range (Fintype.card V)
  edges := range (Fintype.card (Edge H))
  edge := edgeOf H
  edge_subset := by
    intro i hi n hn
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    rw [edgeOf_encE] at hn
    obtain ⟨v, -, rfl⟩ := mem_img.1 hn
    exact mem_range.2 (encV_lt v)
  edge_nonempty := by
    intro i hi
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    rw [edgeOf_encE]
    obtain ⟨v, hv⟩ := H.edge_nonempty e.val e.prop
    exact ⟨encV v, encV_mem_img.2 hv⟩
  no_isolated := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    obtain ⟨e, he, hve⟩ := H.covered v
    refine ⟨encE H ⟨e, he⟩, mem_range.2 (encE_lt H _), ?_⟩
    rw [edgeOf_encE]
    exact encV_mem_img.2 hve

@[simp] lemma toPaper_vertices : (toPaper H).vertices = range (Fintype.card V) := rfl
@[simp] lemma toPaper_edges : (toPaper H).edges = range (Fintype.card (Edge H)) := rfl
@[simp] lemma toPaper_edge (i : ℕ) : (toPaper H).edge i = edgeOf H i := rfl

lemma encE_mem_edges (e : Edge H) : encE H e ∈ (toPaper H).edges :=
  mem_range.2 (encE_lt H e)

lemma encV_mem_vertices (v : V) : encV v ∈ (toPaper H).vertices :=
  mem_range.2 (encV_lt v)

lemma encV_mem_edge (v : V) (e : Edge H) : encV v ∈ (toPaper H).edge (encE H e) ↔ v ∈ e.val := by
  rw [toPaper_edge, edgeOf_encE, encV_mem_img]

lemma indicator_img (X : Set V) (v : V) :
    Paper.Hypergraph.indicator (img X) (encV v) = indicator X v := by
  unfold Paper.Hypergraph.indicator indicator
  by_cases h : v ∈ X
  · simp [h, encV_mem_img.2 h]
  · have : encV v ∉ img X := fun h' => h (encV_mem_img.1 h')
    simp [h, this]

lemma cover_sum (y : ℕ → ℝ) (v : V) :
    ∑ e ∈ (toPaper H).edges.filter (fun e => encV v ∈ (toPaper H).edge e), y e =
      ∑ e : Edge H, if v ∈ e.val then y (encE H e) else 0 := by
  rw [sum_filter, toPaper_edges, sum_range_edges]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (encV_mem_edge H v e) rfl rfl]

def pushE (y : Edge H → ℝ) (i : ℕ) : ℝ :=
  if h : ∃ e : Edge H, encE H e = i then y h.choose else 0

lemma pushE_encE (y : Edge H → ℝ) (e : Edge H) : pushE H y (encE H e) = y e := by
  have h : ∃ e' : Edge H, encE H e' = encE H e := ⟨e, rfl⟩
  rw [pushE, dif_pos h, encE_inj H h.choose_spec]

lemma setCoverCost_eq (X : Set V) :
    (toPaper H).setCoverCost (img X) = setCoverCost H X := by
  unfold Paper.Hypergraph.setCoverCost Paper.Hypergraph.coverCost setCoverCost coverCost
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨fun e => y (encE H e), ⟨fun e => hy0 _ (encE_mem_edges H e), fun v => ?_⟩, ?_⟩
    · have := hy (encV v) (encV_mem_vertices H v)
      rw [indicator_img, cover_sum] at this
      exact this
    · rw [toPaper_edges, sum_range_edges]
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨pushE H y, ⟨fun i hi => ?_, fun n hn => ?_⟩, ?_⟩
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [pushE_encE]; exact hy0 e
    · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
      rw [indicator_img, cover_sum]
      simp only [pushE_encE]
      exact hy v
    · rw [toPaper_edges, sum_range_edges]
      simp only [pushE_encE]

lemma reachable_induce_of_walk {W : Type} {G : SimpleGraph W} {S : Set W} :
    ∀ {s t : W} (p : G.Walk s t) (hp : ∀ u ∈ p.support, u ∈ S),
      (G.induce S).Reachable ⟨s, hp s p.start_mem_support⟩ ⟨t, hp t p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons (v := m) hadj q, hp => by
      have hq : ∀ u ∈ q.support, u ∈ S := fun u hu => hp u (by simp [hu])
      have h1 : (G.induce S).Adj ⟨_, hp _ (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨m, hq m q.start_mem_support⟩ := hadj
      exact h1.reachable.trans (reachable_induce_of_walk q hq)

def toPaperDec {n : ℕ} (D : TreeDecomposition H n) : (toPaper H).TreeDecomposition n where
  tree := D.tree
  isTree := D.isTree
  bag t := img (D.bag t)
  bag_subset t n hn := by
    obtain ⟨v, -, rfl⟩ := mem_img.1 hn
    exact encV_mem_vertices H v
  edge_covered := by
    intro i hi
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    obtain ⟨t, ht⟩ := D.edge_covered e
    exact ⟨t, by rw [toPaper_edge, edgeOf_encE]; exact img_mono ht⟩
  vertex_covered := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    obtain ⟨t, ht⟩ := D.vertex_covered v
    exact ⟨t, encV_mem_img.2 ht⟩
  running_intersection := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    have hs' : v ∈ D.bag s := encV_mem_img.1 hs
    have ht' : v ∈ D.bag t := encV_mem_img.1 ht
    obtain ⟨p, hp⟩ := D.vertex_connected v s t hs' ht'
    exact reachable_induce_of_walk (S := {t | encV v ∈ img (D.bag t)}) p
      (fun u hu => encV_mem_img.2 (hp u hu))

lemma walk_of_induce {W : Type} {G : SimpleGraph W} {S : Set W} :
    ∀ {a b : S} (q : (G.induce S).Walk a b), ∃ p : G.Walk a.1 b.1, ∀ u ∈ p.support, u ∈ S
  | _, _, .nil => ⟨.nil, by simp⟩
  | a, _, .cons (v := m) hadj q => by
      obtain ⟨p, hp⟩ := walk_of_induce q
      have hadj' : G.Adj a.1 m.1 := hadj
      refine ⟨.cons hadj' p, fun u hu => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact a.2
      · exact hp u hu

def ofPaperDec {n : ℕ} (D : (toPaper H).TreeDecomposition n) : TreeDecomposition H n where
  tree := D.tree
  isTree := D.isTree
  bag t := {v | encV v ∈ D.bag t}
  edge_covered := by
    intro e
    obtain ⟨t, ht⟩ := D.edge_covered (encE H e) (encE_mem_edges H e)
    refine ⟨t, fun v hv => ?_⟩
    exact ht ((encV_mem_edge H v e).2 hv)
  vertex_covered := by
    intro v
    exact D.vertex_covered (encV v) (encV_mem_vertices H v)
  vertex_connected := by
    intro v s t hs ht
    have hc := D.running_intersection (encV v) (encV_mem_vertices H v)
    obtain ⟨q⟩ := hc ⟨s, hs⟩ ⟨t, ht⟩
    exact walk_of_induce q

lemma optimalWidth_eq (bP : Finset ℕ → ℝ) (bV : Set V → ℝ)
    (h : ∀ X : Set V, bP (img X) = bV X) :
    (toPaper H).optimalWidth bP = optimalWidth H bV := by
  unfold Paper.Hypergraph.optimalWidth optimalWidth
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, D, rfl⟩
    refine ⟨n, ofPaperDec H D, ?_⟩
    unfold Paper.Hypergraph.TreeDecomposition.bagWidth decompositionWidth
    congr 1
    ext c
    simp only [Set.mem_range]
    refine exists_congr fun t => ?_
    have : img ((ofPaperDec H D).bag t) = D.bag t := img_preimage (D.bag_subset t)
    rw [← h, this]
  · rintro ⟨n, D, rfl⟩
    refine ⟨n, toPaperDec H D, ?_⟩
    unfold Paper.Hypergraph.TreeDecomposition.bagWidth decompositionWidth
    congr 1
    ext c
    simp only [Set.mem_range]
    refine exists_congr fun t => ?_
    rw [← h]
    rfl

lemma fhw_eq : (toPaper H).fhw = fractionalHypertreeWidth H := by
  unfold Paper.Hypergraph.fhw fractionalHypertreeWidth
  exact optimalWidth_eq H _ _ (setCoverCost_eq H)

def pushV (w : V → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ v : V, encV v = n then w h.choose else 0

lemma pushV_encV (w : V → ℝ) (v : V) : pushV w (encV v) = w v := by
  have h : ∃ v' : V, encV v' = encV v := ⟨v, rfl⟩
  rw [pushV, dif_pos h, encV_inj h.choose_spec]

lemma modularValue_img (w : ℕ → ℝ) (X : Set V) :
    Paper.Hypergraph.modularValue w (img X) = modularCost (fun v => w (encV v)) X := by
  unfold Paper.Hypergraph.modularValue modularCost
  rw [sum_img]

lemma adw_eq : (toPaper H).adw = adaptiveWidth H := by
  unfold Paper.Hypergraph.adw adaptiveWidth
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨fun v => w (encV v), ⟨fun v => hw0 _, fun e => ?_⟩, ?_⟩
    · have := hw1 (encE H e) (encE_mem_edges H e)
      rw [toPaper_edge, edgeOf_encE, sum_img] at this
      exact this
    · exact optimalWidth_eq H _ _ (modularValue_img w)
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨pushV w, ⟨fun n => ?_, fun i hi => ?_⟩, ?_⟩
    · unfold pushV; split_ifs
      · exact hw0 _
      · exact le_rfl
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [toPaper_edge, edgeOf_encE, sum_img]
      simp only [pushV_encV]
      exact hw1 e
    · refine (optimalWidth_eq H _ _ (fun X => ?_)).symm
      rw [modularValue_img]
      simp only [pushV_encV]

lemma primal_adj_iff (u v : V) :
    (toPaper H).primal.Adj (encV u) (encV v) ↔ (primal H).Adj u v := by
  constructor
  · rintro ⟨hne, i, hi, hu, hv⟩
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    exact ⟨fun h => hne (by rw [h]), e.val, e.prop, (encV_mem_edge H u e).1 hu,
      (encV_mem_edge H v e).1 hv⟩
  · rintro ⟨hne, e, he, hu, hv⟩
    exact ⟨fun h => hne (encV_inj h), encE H ⟨e, he⟩, encE_mem_edges H _,
      (encV_mem_edge H u ⟨e, he⟩).2 hu, (encV_mem_edge H v ⟨e, he⟩).2 hv⟩

lemma independenceNumber_le :
    (toPaper H).independenceNumber ≤ independenceNumber H := by
  unfold Paper.Hypergraph.independenceNumber
  refine Finset.sup_le fun S hS => ?_
  rw [mem_filter, mem_powerset] at hS
  obtain ⟨hsub, hind⟩ := hS
  have hT : ({v : V | encV v ∈ S} : Set V).ncard = S.card := by
    have h1 : encV '' ({v : V | encV v ∈ S} : Set V) = (S : Set ℕ) := by
      ext n
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hn
        obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 (hsub hn))
        exact ⟨v, hn, rfl⟩
    rw [← Set.ncard_coe_finset, ← h1, Set.ncard_image_of_injective _ encV_inj]
  unfold independenceNumber
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨{v : V | encV v ∈ S}, hT, ?_⟩
  · rintro k ⟨T, rfl, -⟩
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card T
  · intro u hu v hv hadj
    exact hind _ hu _ hv ((primal_adj_iff H u v).2 hadj)

def encI : V ⊕ Edge H → ℕ ⊕ ℕ := Sum.map encV (encE H)

lemma encI_inj : Function.Injective (encI H) :=
  Function.Injective.sumMap encV_inj (encE_inj H)

lemma incidence_adj_iff (a b : V ⊕ Edge H) :
    (toPaper H).incidence.Adj (encI H a) (encI H b) ↔ (incidence H).Adj a b := by
  rcases a with v | e <;> rcases b with u | f
  · exact ⟨fun h => h.elim, fun h => h.elim⟩
  · show (encE H f ∈ (toPaper H).edges ∧ encV v ∈ (toPaper H).edge (encE H f)) ↔ v ∈ f.val
    rw [encV_mem_edge]
    exact ⟨fun h => h.2, fun h => ⟨encE_mem_edges H f, h⟩⟩
  · show (encE H e ∈ (toPaper H).edges ∧ encV u ∈ (toPaper H).edge (encE H e)) ↔ u ∈ e.val
    rw [encV_mem_edge]
    exact ⟨fun h => h.2, fun h => ⟨encE_mem_edges H e, h⟩⟩
  · exact ⟨fun h => h.elim, fun h => h.elim⟩

lemma mem_incidenceVertices {z : ℕ ⊕ ℕ} (hz : z ∈ (toPaper H).incidenceVertices) :
    ∃ a, encI H a = z := by
  unfold Paper.Hypergraph.incidenceVertices at hz
  rw [mem_union, mem_map, mem_map] at hz
  rcases hz with ⟨n, hn, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    exact ⟨Sum.inl v, rfl⟩
  · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    exact ⟨Sum.inr e, rfl⟩

lemma degeneracy_le : (toPaper H).degeneracy ≤ incidenceDegeneracy H := by
  unfold Paper.Hypergraph.degeneracy
  refine Nat.sInf_le ?_
  intro S hS hne
  by_contra hcon
  push Not at hcon
  set T : Set (V ⊕ Edge H) := {a | encI H a ∈ S}
  let F : (incidence H).Subgraph := (⊤ : (incidence H).Subgraph).induce T
  have hdeg : ∀ a ∈ T, (F.neighborSet a).ncard =
      (S.filter ((toPaper H).incidence.Adj (encI H a))).card := by
    intro a ha
    have h1 : F.neighborSet a =
        ((univ.filter fun b => encI H b ∈ S ∧ (incidence H).Adj a b) : Set (V ⊕ Edge H)) := by
      ext b
      simp only [SimpleGraph.Subgraph.mem_neighborSet, F, SimpleGraph.Subgraph.induce_adj,
        SimpleGraph.Subgraph.top_adj, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, T]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨ha, h.1, h.2⟩⟩
    rw [h1, Set.ncard_coe_finset]
    have h2 : S.filter ((toPaper H).incidence.Adj (encI H a)) =
        (univ.filter fun b => encI H b ∈ S ∧ (incidence H).Adj a b).image (encI H) := by
      ext z
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hz, hadj⟩
        obtain ⟨b, rfl⟩ := mem_incidenceVertices H (hS hz)
        exact ⟨b, ⟨hz, (incidence_adj_iff H a b).1 hadj⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hadj⟩, rfl⟩
        exact ⟨hb, (incidence_adj_iff H a b).2 hadj⟩
    rw [h2, card_image_of_injective _ (encI_inj H)]
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨a0, rfl⟩ := mem_incidenceVertices H (hS hz0)
  have hFne : F.verts.Nonempty := ⟨a0, hz0⟩
  set k := sInf ((fun v => (F.neighborSet v).ncard) '' F.verts) with hk
  have hk1 : incidenceDegeneracy H + 1 ≤ k := by
    refine le_csInf (hFne.image _) ?_
    rintro m ⟨a, ha, rfl⟩
    show _ ≤ (F.neighborSet a).ncard
    rw [hdeg a ha]
    exact hcon _ ha
  have hk2 : k ≤ incidenceDegeneracy H := by
    unfold incidenceDegeneracy
    have hmem : k ∈ {k | ∃ F : (incidence H).Subgraph, F.verts.Nonempty ∧
        k = sInf ((fun v => (F.neighborSet v).ncard) '' F.verts)} := ⟨F, hFne, rfl⟩
    apply le_csSup _ hmem
    refine ⟨Fintype.card (V ⊕ Edge H), ?_⟩
    rintro m ⟨G, ⟨b, hb⟩, rfl⟩
    refine (Nat.sInf_le (Set.mem_image_of_mem _ hb)).trans ?_
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  omega

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (H : FiniteHypergraph V),
      InputHypergraph H →
      (2 ≤ adaptiveWidth H →
        fractionalHypertreeWidth H ≤ C * (incidenceDegeneracy H : ℝ) * adaptiveWidth H *
          logTwo (adaptiveWidth H) ∧
        fractionalHypertreeWidth H ≤ C * max 1 (logTwo (independenceNumber H : ℝ)) *
          adaptiveWidth H * logTwo (adaptiveWidth H)) ∧
      (adaptiveWidth H < 2 →
        fractionalHypertreeWidth H ≤ C * (incidenceDegeneracy H : ℝ) ∧
        fractionalHypertreeWidth H ≤ C * max 1 (logTwo (independenceNumber H : ℝ))) := by
  obtain ⟨C, hC, hmain⟩ := Paper.Hypergraph.main_width_comparison
  refine ⟨C, hC, fun V _ H hH => ?_⟩
  have hne : (toPaper H).vertices.Nonempty := by
    obtain ⟨v⟩ := hH.1
    exact ⟨encV v, encV_mem_vertices H v⟩
  obtain ⟨h1, h2⟩ := hmain (toPaper H) hne
  rw [fhw_eq, adw_eq] at h1 h2
  have hlam1 : (toPaper H).lambda ≤ (incidenceDegeneracy H : ℝ) :=
    (min_le_left _ _).trans (by exact_mod_cast degeneracy_le H)
  have hlam2 : (toPaper H).lambda ≤ max 1 (logTwo (independenceNumber H : ℝ)) := by
    refine (min_le_right _ _).trans (max_le_max le_rfl ?_)
    unfold logTwo
    refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    have hle : ((toPaper H).independenceNumber : ℝ) ≤ (independenceNumber H : ℝ) := by
      exact_mod_cast independenceNumber_le H
    rcases Nat.eq_zero_or_pos (toPaper H).independenceNumber with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) hle
  have hlam0 : 0 ≤ (toPaper H).lambda := by
    unfold Paper.Hypergraph.lambda
    exact le_min (Nat.cast_nonneg _) (le_max_left _ _ |>.trans' zero_le_one)
  constructor
  · intro ha
    have hlog : 0 ≤ logTwo (adaptiveWidth H) := by
      unfold logTwo
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    have hlog2 : 1 ≤ logTwo (adaptiveWidth H) := by
      unfold logTwo
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      simpa using Real.log_le_log (by norm_num) ha
    have key : fractionalHypertreeWidth H ≤
        C * (toPaper H).lambda * adaptiveWidth H * logTwo (adaptiveWidth H) := by
      by_cases ha' : 2 ≤ adaptiveWidth H
      · exact h1 ha'
      · exact absurd ha ha'
    have hpos : 0 ≤ C * adaptiveWidth H * logTwo (adaptiveWidth H) := by positivity
    constructor
    · refine key.trans ?_
      have := mul_le_mul_of_nonneg_left hlam1 hpos
      nlinarith
    · refine key.trans ?_
      have := mul_le_mul_of_nonneg_left hlam2 hpos
      nlinarith
  · intro ha
    have key := h2 ha
    constructor
    · exact key.trans (mul_le_mul_of_nonneg_left hlam1 hC.le)
    · exact key.trans (mul_le_mul_of_nonneg_left hlam2 hC.le)

end SparseIncidenceHom.WidthComparison.Transfer

open SparseIncidenceHom.WidthComparison in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (H : FiniteHypergraph V),
      InputHypergraph H →
      (2 ≤ adaptiveWidth H →
        fractionalHypertreeWidth H ≤ C * (incidenceDegeneracy H : ℝ) * adaptiveWidth H *
          logTwo (adaptiveWidth H) ∧
        fractionalHypertreeWidth H ≤ C * max 1 (logTwo (independenceNumber H : ℝ)) *
          adaptiveWidth H * logTwo (adaptiveWidth H)) ∧
      (adaptiveWidth H < 2 →
        fractionalHypertreeWidth H ≤ C * (incidenceDegeneracy H : ℝ) ∧
        fractionalHypertreeWidth H ≤ C * max 1 (logTwo (independenceNumber H : ℝ))) :=
  SparseIncidenceHom.WidthComparison.Transfer.main
