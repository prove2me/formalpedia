-- Prove2me | solution 1 for SparseIncidenceHom.WidthComparison.common_modular_separator_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:05:20.014114+00:00
-- url     : https://prove2.me/submissions/dd573a50-b2df-4310-8d4d-dec8a3cb380b

import Mathlib
import Definitions.hex_66.hex_43.Def_SparseIncidenceHom_WidthComparison_Separators
import Definitions.hex_58.hex_0b.Def_SparseIncidenceHom_Lanzinger_Formalized3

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

def pushV (w : V → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ v : V, encV v = n then w h.choose else 0

lemma pushV_encV (w : V → ℝ) (v : V) : pushV w (encV v) = w v := by
  have h : ∃ v' : V, encV v' = encV v := ⟨v, rfl⟩
  rw [pushV, dif_pos h, encV_inj h.choose_spec]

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

end SparseIncidenceHom.WidthComparison.Transfer

open Finset

noncomputable section

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

variable {V : Type} [Fintype V] (H : FiniteHypergraph V)

lemma coverCost_eq (x : V → ℝ) :
    (toPaper H).coverCost (pushV x) = coverCost H x := by
  unfold Paper.Hypergraph.coverCost coverCost
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨fun e => y (encE H e), ⟨fun e => hy0 _ (encE_mem_edges H e), fun v => ?_⟩, ?_⟩
    · have := hy (encV v) (encV_mem_vertices H v)
      rw [pushV_encV, cover_sum] at this
      exact this
    · rw [toPaper_edges, sum_range_edges]
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨pushE H y, ⟨fun i hi => ?_, fun n hn => ?_⟩, ?_⟩
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [pushE_encE]; exact hy0 e
    · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
      rw [pushV_encV, cover_sum]
      simp only [pushE_encE]
      exact hy v
    · rw [toPaper_edges, sum_range_edges]
      simp only [pushE_encE]

lemma paper_vertexDistance_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) {u v : ℕ} (hu : u ∈ P.vertices) :
    P.vertexDistance x u v = P.vertexDistance z u v := by
  unfold Paper.Hypergraph.vertexDistance
  congr 1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_setOf_eq]
  refine or_congr Iff.rfl ?_
  refine exists_congr fun p => and_congr Iff.rfl ?_
  rw [Finset.sum_congr rfl (fun w hw => hxz w (P.walk_vertices p hu w (List.mem_toFinset.mp hw)))]

lemma paper_edgeDistance_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) {e f : ℕ} (he : e ∈ P.edges) :
    P.edgeDistance x e f = P.edgeDistance z e f := by
  unfold Paper.Hypergraph.edgeDistance
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun u => ?_
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    exact ⟨hu, v, hv, paper_vertexDistance_congr P hxz (P.edge_subset e he hu)⟩
  · rintro ⟨hu, v, hv, rfl⟩
    exact ⟨hu, v, hv, (paper_vertexDistance_congr P hxz (P.edge_subset e he hu)).symm⟩

lemma paper_FB_congr (P : Paper.Hypergraph) {γ x z : ℕ → ℝ} {θ : ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) :
    P.FractionalBalanced γ θ x ↔ P.FractionalBalanced γ θ z := by
  unfold Paper.Hypergraph.FractionalBalanced Paper.Hypergraph.UnitDemand
  have hs : ∀ e ∈ P.edges, ∑ f ∈ P.edges, γ f * P.edgeDistance x e f =
      ∑ f ∈ P.edges, γ f * P.edgeDistance z e f := fun e he =>
    Finset.sum_congr rfl (fun f _ => by rw [paper_edgeDistance_congr P hxz he])
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => hxz v hv ▸ h1 v hv, fun e he => ?_⟩
    rw [← hs e he]; exact h2 e he
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => (hxz v hv).symm ▸ h1 v hv, fun e he => ?_⟩
    rw [hs e he]; exact h2 e he

lemma paper_coverCost_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) : P.coverCost x = P.coverCost z := by
  unfold Paper.Hypergraph.coverCost Paper.Hypergraph.Cover
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun y => and_congr (and_congr Iff.rfl ?_) Iff.rfl
  exact forall₂_congr fun v hv => by rw [hxz v hv]

lemma pushV_pull_agree (x : ℕ → ℝ) :
    ∀ n ∈ (toPaper H).vertices, pushV (fun v : V => x (encV v)) n = x n := by
  intro n hn
  obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
  rw [pushV_encV]

lemma pull_walk {a b : ℕ} (q : (toPaper H).primal.Walk a b) : ∀ (u : V), encV u = a →
    ∃ (v : V) (p : (primal H).Walk u v), encV v = b ∧ p.support.map encV = q.support := by
  induction q with
  | nil => intro u hu; exact ⟨u, .nil, hu, by simp [hu]⟩
  | @cons a m b hadj q ih =>
      intro u hu
      have hmV : m ∈ (toPaper H).vertices := by
        obtain ⟨_, e, he, _, hm⟩ := hadj
        exact (toPaper H).edge_subset e he hm
      obtain ⟨w, rfl⟩ := exists_encV (mem_range.1 hmV)
      subst hu
      have hadj' : (primal H).Adj u w := (primal_adj_iff H u w).1 hadj
      obtain ⟨v, p, hv, hp⟩ := ih w rfl
      exact ⟨v, .cons hadj' p, hv, by simp [hp]⟩

lemma push_walk {u v : V} (p : (primal H).Walk u v) :
    ∃ q : (toPaper H).primal.Walk (encV u) (encV v), q.support = p.support.map encV := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a m b hadj p ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.cons ((primal_adj_iff H a m).2 hadj) q, by simp [hq]⟩

lemma truncatedVertexDistance_eq (x : V → ℝ) (u v : V) :
    (toPaper H).vertexDistance (pushV x) (encV u) (encV v) =
      truncatedVertexDistance H x u v := by
  unfold Paper.Hypergraph.vertexDistance truncatedVertexDistance
  congr 1
  rw [Set.insert_eq]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨v', p, hv', hp⟩ := pull_walk H q u rfl
    obtain rfl := encV_inj hv'
    refine ⟨p, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      have := hq.support_nodup
      rw [← hp] at this
      exact this.of_map _
    · rw [List.sum_toFinset _ hq.support_nodup, ← hp, List.map_map, pathCost]
      congr 1
      apply List.map_congr_left
      intro z _
      simp [pushV_encV]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := push_walk H p
    have hnd : q.support.Nodup := by rw [hq]; exact hp.support_nodup.map encV_inj
    refine ⟨q, SimpleGraph.Walk.isPath_def _ |>.2 hnd, ?_⟩
    symm
    rw [List.sum_toFinset _ hnd, hq, List.map_map, pathCost]
    congr 1
    apply List.map_congr_left
    intro z _
    show pushV x (encV z) = x z
    rw [pushV_encV]

lemma edgeDistance_eq (x : V → ℝ) (e f : Edge H) :
    (toPaper H).edgeDistance (pushV x) (encE H e) (encE H f) = edgeDistance H x e f := by
  unfold Paper.Hypergraph.edgeDistance edgeDistance
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [toPaper_edge, edgeOf_encE] at ha hb
    obtain ⟨u, hu, rfl⟩ := mem_img.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_img.1 hb
    exact ⟨u, v, hu, hv, (truncatedVertexDistance_eq H x u v)⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨encV u, (encV_mem_edge H u e).2 hu, encV v, (encV_mem_edge H v f).2 hv,
      (truncatedVertexDistance_eq H x u v).symm⟩

lemma totalEdgeWeight_eq (γ : Edge H → ℝ) :
    ∑ f ∈ (toPaper H).edges, pushE H γ f = totalEdgeWeight H γ := by
  rw [toPaper_edges, sum_range_edges, totalEdgeWeight]
  simp only [pushE_encE]

lemma fractionalSeparator_iff (γ : Edge H → ℝ) (θ : ℝ) (x : V → ℝ) :
    (toPaper H).FractionalBalanced (pushE H γ) θ (pushV x) ↔ IsFractionalSeparator H γ θ x := by
  unfold Paper.Hypergraph.FractionalBalanced Paper.Hypergraph.UnitDemand IsFractionalSeparator
  rw [totalEdgeWeight_eq]
  have hsum : ∀ e : Edge H, ∑ f ∈ (toPaper H).edges,
      pushE H γ f * (toPaper H).edgeDistance (pushV x) (encE H e) f =
      ∑ f : Edge H, γ f * edgeDistance H x e f := by
    intro e
    rw [toPaper_edges, sum_range_edges]
    simp only [pushE_encE, edgeDistance_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · have := h1 (encV v) (encV_mem_vertices H v)
      rwa [pushV_encV] at this
    · have := h2 (encE H e) (encE_mem_edges H e)
      rwa [hsum] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, fun i hi => ?_⟩
    · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
      rw [pushV_encV]; exact h1 v
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [hsum]; exact h2 e

lemma edgeWeight_iff (γ : Edge H → ℝ) :
    (toPaper H).EdgeWeight (pushE H γ) ↔ IsEdgeWeight H γ := by
  unfold Paper.Hypergraph.EdgeWeight IsEdgeWeight
  rw [totalEdgeWeight_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, ?_⟩
    · have := h1 (encE H e) (encE_mem_edges H e)
      rwa [pushE_encE] at this
    · by_contra hcon
      push Not at hcon
      have : totalEdgeWeight H γ = 0 := by
        unfold totalEdgeWeight; exact Finset.sum_eq_zero fun e _ => hcon e
      linarith
  · rintro ⟨h1, e0, he0⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [pushE_encE]; exact h1 e
    · unfold totalEdgeWeight
      have hpos : 0 < γ e0 := lt_of_le_of_ne (h1 e0).1 (Ne.symm he0)
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => (h1 e).1) (mem_univ e0))

lemma separatorOptimum_eq (γ : Edge H → ℝ) (θ : ℝ) :
    (toPaper H).beta θ (pushE H γ) = separatorOptimum H γ θ := by
  unfold Paper.Hypergraph.beta separatorOptimum fractionalSeparators
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun v => x (encV v), ?_, ?_⟩
    · rw [← fractionalSeparator_iff]
      exact (paper_FB_congr _ (pushV_pull_agree H x)).2 hx
    · rw [← coverCost_eq]
      exact paper_coverCost_congr _ (pushV_pull_agree H x)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pushV x, (fractionalSeparator_iff H γ θ x).2 hx, (coverCost_eq H x).symm⟩

end SparseIncidenceHom.WidthComparison.Transfer

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

lemma sum_range_vertices {V : Type} [Fintype V] (g : ℕ → ℝ) :
    ∑ i ∈ range (Fintype.card V), g i = ∑ v : V, g (encV v) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (Fintype.equivFin V) (fun i => g i)).symm

theorem ms_common_modular_separator_witness {V : Type} [Fintype V]
    (J : FiniteHypergraph V) (γ : Edge J → ℝ) (hγ : IsEdgeWeight J γ)
    (θ : ℝ) (hθ : 0 < θ ∧ θ < 1) :
    ∃ w : V → ℝ, IsModularWeight J w ∧
      ∀ x : V → ℝ, IsFractionalSeparator J γ θ x →
        separatorOptimum J γ θ ≤ ∑ v : V, w v * x v := by
  obtain ⟨w, ⟨hw0, hw1⟩, hmin⟩ :=
    (toPaper J).fractional_cover_minimax ((edgeWeight_iff J γ).2 hγ) hθ
  refine ⟨fun v => w (encV v), ⟨fun v => hw0 _, fun e => ?_⟩, fun x hx => ?_⟩
  · have := hw1 (encE J e) (encE_mem_edges J e)
    rw [toPaper_edge, edgeOf_encE, sum_img] at this
    exact this
  · have h := hmin (pushV x) ((fractionalSeparator_iff J γ θ x).2 hx)
    rw [separatorOptimum_eq, toPaper_vertices, sum_range_vertices] at h
    simpa only [pushV_encV] using h

end SparseIncidenceHom.WidthComparison.Transfer

open SparseIncidenceHom.WidthComparison in
theorem solution {V : Type} [Fintype V]
    (J : FiniteHypergraph V) (γ : Edge J → ℝ) (hγ : IsEdgeWeight J γ)
    (θ : ℝ) (hθ : 0 < θ ∧ θ < 1) :
    ∃ w : V → ℝ, IsModularWeight J w ∧
      ∀ x : V → ℝ, IsFractionalSeparator J γ θ x →
        separatorOptimum J γ θ ≤ ∑ v : V, w v * x v := by
  apply SparseIncidenceHom.WidthComparison.Transfer.ms_common_modular_separator_witness <;> assumption
