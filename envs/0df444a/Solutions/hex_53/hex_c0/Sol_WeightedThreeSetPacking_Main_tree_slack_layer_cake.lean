-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tree_slack_layer_cake
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:44:08.587433+00:00
-- url     : https://prove2.me/submissions/92391c7d-72d4-4ad1-8e6f-7208d280c320

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem remaining_succ_subset (D : Analysis V) (i : ℕ) :
    remaining D (i+1) ⊆ remaining D i := by
  intro x hx
  simp only [remaining, Finset.mem_filter] at hx
  exact hx.1

theorem remaining_subset_A (D : Analysis V) : ∀ i, remaining D i ⊆ D.A
  | 0 => by simp [remaining]
  | i+1 => (remaining_succ_subset D i).trans (remaining_subset_A D i)

theorem linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hl : linked D i I u w) : linked D i J u w :=
  ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : linked D i I u w) : linked D i I w u := by
  obtain ⟨hu, hw, e, he, hl, h⟩ := h
  exact ⟨hw, hu, e, he, hl, h.symm⟩

theorem rtg_linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i I) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem rtg_linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hr : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i J) u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (linked_mono D i h hbc)

theorem component_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) (v : V) :
    component D i I v ⊆ component D i J v := by
  intro u hu
  simp only [component, Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, rtg_linked_mono D i h hu.2⟩

theorem component_eq_of_reach (D : Analysis V) (i : ℕ) (I : Finset V) {v w : V}
    (h : Relation.ReflTransGen (linked D i I) v w) :
    component D i I w = component D i I v := by
  ext u
  simp only [component, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h2⟩; exact ⟨hu, h.trans h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨hu, (rtg_linked_symm D i I h).trans h2⟩

theorem remaining_three_eq (D : Analysis V) :
    remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl

theorem mem_remaining_three (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    v ∈ remaining D 2 ∧ (component D 3 (remaining D 2) v).card < D.cutoff ∧
      component D 3 (remaining D 2) v = component D 3 D.A v := by
  rw [remaining_three_eq, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.resolve_left (by norm_num)⟩

/-- For a vertex of `remaining D 3`, its layer-3 component inside `remaining D 3`
equals its layer-3 component in all of `A`. -/
theorem component_three_eq (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    component D 3 (remaining D 3) v = component D 3 D.A v := by
  obtain ⟨hv2, hcard, hcomp⟩ := mem_remaining_three D hv
  have hR2A := remaining_subset_A D 2
  have key : ∀ w, Relation.ReflTransGen (linked D 3 (remaining D 2)) v w →
      w ∈ remaining D 3 ∧ Relation.ReflTransGen (linked D 3 (remaining D 3)) v w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc2 : c ∈ remaining D 2 := hbc.2.1
      have hreach : Relation.ReflTransGen (linked D 3 (remaining D 2)) v c := hvb.tail hbc
      have e1 := component_eq_of_reach D 3 _ hreach
      have e2 := component_eq_of_reach D 3 D.A
        (rtg_linked_mono D 3 hR2A hreach)
      have hc3 : c ∈ remaining D 3 := by
        rw [remaining_three_eq, Finset.mem_filter]
        refine ⟨hc2, by rw [e1]; exact hcard, Or.inr (by rw [e1, e2]; exact hcomp)⟩
      exact ⟨hc3, ih.2.tail ⟨ih.1, hc3, hbc.2.2⟩⟩
  apply Finset.Subset.antisymm
  · exact component_mono D 3 (remaining_subset_A D 3) v
  · rw [← hcomp]
    intro u hu
    simp only [component, Finset.mem_filter] at hu ⊢
    exact key u hu.2

theorem finalComponent_spec (D : Analysis V) {T : Finset V} (hT : FinalComponent D T) :
    ∃ v ∈ remaining D 3, T = component D 3 D.A v ∧ T ⊆ D.A ∧ T.card < D.cutoff := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨-, hcard, hcomp⟩ := mem_remaining_three D hv
  refine ⟨v, hv, component_three_eq D hv, ?_, ?_⟩
  · intro u hu; exact remaining_subset_A D 3 (Finset.mem_filter.1 hu).1
  · rw [component_three_eq D hv, ← hcomp]; exact hcard

theorem mem_neighbors (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  simp [neighbors]

theorem mem_claw (D : Analysis V) (u o : V) :
    o ∈ claw D u ↔ o ∈ D.O ∧ D.center o = u := by
  simp [claw]

/-- Claw members are the center or adjacent to it. -/
theorem claw_adj (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) : u ∈ D.A ∧ (o = u ∨ D.graph.Adj o u) := by
  rw [mem_claw] at ho
  have h := (hvalid.2.2.2.2.2 o ho.1).1
  rw [ho.2, mem_neighbors] at h
  rcases h with ⟨hu, h | ⟨x, hx, hadj⟩⟩
  · exact ⟨hu, Or.inl (Finset.mem_singleton.1 h).symm⟩
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hu, Or.inr hadj⟩

theorem claw_common (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) (hoA : o ∈ D.A) : o = u := by
  obtain ⟨huA, h | h⟩ := claw_adj D hvalid ho
  · exact h
  · exact absurd h (hvalid.2.1 o hoA u huA (D.graph.ne_of_adj h))

theorem claw_card (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) :
    (claw D u).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (hvalid.2.2.2.2.1 u hu)
  intro o ho
  have hoO := ((mem_claw D u o).1 ho).1
  rw [mem_neighbors]
  rcases (claw_adj D hvalid ho).2 with h | h
  · exact ⟨hoO, Or.inl (by simp [h])⟩
  · exact ⟨hoO, Or.inr ⟨u, by simp, h.symm⟩⟩

theorem s0_ge : (18 : ℕ) ≤ 3 * s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

theorem sqm_nonneg_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) :
    squareMass D X ≤ squareMass D Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

end L46Aux

namespace L42Aux

open Classical

/-- Two distinct paths with the same endpoints yield a cycle of length at most
the sum of their lengths. -/
theorem egirth_le_of_two_paths {V : Type} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    G.egirth ≤ ((p.length + q.length : ℕ) : ℕ∞) := by
  let s : Set (Sym2 V) := {e | e ∈ p.edges ∨ e ∈ q.edges}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet s
  have hHG : H ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with h | h
    · exact p.adj_of_mem_edges h
    · exact q.adj_of_mem_edges h
  have hpH : ∀ e, e ∈ p.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqH : ∀ e, e ∈ q.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hnotacyc : ¬ H.IsAcyclic := by
    intro hac
    have := SimpleGraph.IsAcyclic.path_unique hac ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
    have h2 : p.transfer H hpH = q.transfer H hqH := congrArg Subtype.val this
    apply hne
    have h3 := congrArg (fun w => w.transfer G (fun e he =>
      SimpleGraph.edgeSet_mono hHG (w.edges_subset_edgeSet he))) h2
    simpa [SimpleGraph.Walk.transfer_transfer, SimpleGraph.Walk.transfer_self] using h3
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotacyc
  obtain ⟨a, c, hc⟩ := hnotacyc
  have hcG := hc.mapLe hHG
  refine le_trans (SimpleGraph.egirth_le_length hcG) ?_
  have hlen : (c.mapLe hHG).length = c.length := by simp
  rw [hlen]
  have hnd : c.edges.Nodup := hc.edges_nodup
  have hsub : c.edges.toFinset ⊆ p.edges.toFinset ∪ q.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    have := c.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    rcases this.1 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at h1
  have h2 := Finset.card_union_le p.edges.toFinset q.edges.toFinset
  have h3 := List.toFinset_card_le p.edges
  have h4 := List.toFinset_card_le q.edges
  rw [SimpleGraph.Walk.length_edges] at h1 h3 h4
  exact_mod_cast (by omega : c.length ≤ p.length + q.length)


variable {V : Type} [Fintype V] [DecidableEq V]
end L42Aux

namespace L32Alg

/-- Layer-cake form of Thiery's tree-slack lemma (Lemma 2.4.5), for an arbitrary finite
set `T`: if every subset `U ⊆ T` has nonnegative joint slack
`Σ_{v∈U} d v - Σ_{h∈U} Σ_{t ∈ B h ∩ U} w t²`, and blockers are no heavier than their
heads, then the weighted sum `Σ_v d v / w v` dominates `Σ_h w²(B h ∩ T)/w h`. -/
theorem layer_cake {V : Type} [DecidableEq V] (T : Finset V) (w d : V → ℝ) (B : V → Finset V)
    (hw : ∀ v ∈ T, 0 < w v) (hB : ∀ h ∈ T, ∀ t ∈ B h, t ∈ T → w t ≤ w h)
    (hG : ∀ U ⊆ T, 0 ≤ ∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2)) :
    0 ≤ ∑ v ∈ T, (d v - ∑ t ∈ (B v).filter (· ∈ T), w t ^ 2) / w v := by
  -- claim: for all U ⊆ T and λ ≥ max_U w, G(U)/λ ≤ φ(U)
  have claim : ∀ n, ∀ U ⊆ T, U.card = n → ∀ lam : ℝ, 0 < lam → (∀ v ∈ U, w v ≤ lam) →
      (∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2)) / lam ≤
        ∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2) / w v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro U hUT hn lam hlam hle
    rcases U.eq_empty_or_nonempty with hU | hU
    · subst hU; simp
    obtain ⟨vM, hvMU, hvM⟩ := Finset.exists_mem_eq_sup' hU w
    have hleM : ∀ v ∈ U, w v ≤ w vM := fun v hv => hvM ▸ Finset.le_sup' w hv
    set M := w vM with hM
    have hMpos : 0 < M := hw vM (hUT hvMU)
    set U' := U.filter (fun v => w v < M) with hU'
    have hU'U : U' ⊆ U := Finset.filter_subset _ _
    have hcard : U'.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨hU'U, fun h => ?_⟩
      have := h hvMU
      simp [hU'] at this
      exact lt_irrefl _ this.2
    -- for heads in U', blockers in U lie in U'
    have hfilt : ∀ v ∈ U', (B v).filter (· ∈ U) = (B v).filter (· ∈ U') := by
      intro v hv
      have hv' := Finset.mem_filter.1 hv
      ext t
      simp only [Finset.mem_filter, hU']
      constructor
      · rintro ⟨htB, htU⟩
        exact ⟨htB, htU, lt_of_le_of_lt (hB v (hUT hv'.1) t htB (hUT htU)) hv'.2⟩
      · rintro ⟨htB, htU, -⟩; exact ⟨htB, htU⟩
    set f : V → ℝ := fun v => d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2 with hf
    set f' : V → ℝ := fun v => d v - ∑ t ∈ (B v).filter (· ∈ U'), w t ^ 2 with hf'
    have hff' : ∀ v ∈ U', f v = f' v := by intro v hv; simp only [hf, hf', hfilt v hv]
    have IH := ih U'.card hcard U' (hU'U.trans hUT) rfl M hMpos
      (fun v hv => (Finset.mem_filter.1 hv).2.le)
    -- split U into U' and the top level
    have hsplit1 : ∑ v ∈ U, f v = ∑ v ∈ U', f' v + ∑ v ∈ U.filter (fun v => ¬ w v < M), f v := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun v => w v < M)]
      congr 1
      exact Finset.sum_congr rfl hff'
    have hsplit2 : ∑ v ∈ U, f v / w v =
        ∑ v ∈ U', f' v / w v + ∑ v ∈ U.filter (fun v => ¬ w v < M), f v / M := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun v => w v < M)]
      congr 1
      · exact Finset.sum_congr rfl (fun v hv => by rw [hff' v hv])
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        have hv' := Finset.mem_filter.1 hv
        rw [le_antisymm (hleM v hv'.1) (not_lt.1 hv'.2)]
    have hGU : 0 ≤ ∑ v ∈ U, f v := hG U hUT
    have htop : ∑ v ∈ U.filter (fun v => ¬ w v < M), f v / M =
        (∑ v ∈ U.filter (fun v => ¬ w v < M), f v) / M := by rw [Finset.sum_div]
    have hlamM : M ≤ lam := hle vM hvMU
    have h1 : (∑ v ∈ U, f v) / lam ≤ (∑ v ∈ U, f v) / M :=
      div_le_div_of_nonneg_left hGU hMpos hlamM
    have h2 : (∑ v ∈ U, f v) / M = (∑ v ∈ U', f' v) / M +
        (∑ v ∈ U.filter (fun v => ¬ w v < M), f v) / M := by rw [hsplit1, add_div]
    show (∑ v ∈ U, f v) / lam ≤ ∑ v ∈ U, f v / w v
    rw [hsplit2, htop]
    linarith
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT; simp
  obtain ⟨vM, hvMT, hvM⟩ := Finset.exists_mem_eq_sup' hT w
  have hMpos : 0 < T.sup' hT w := by rw [hvM]; exact hw vM hvMT
  have := claim T.card T le_rfl rfl (T.sup' hT w) hMpos (fun v hv => Finset.le_sup' w hv)
  have h0 := div_nonneg (hG T le_rfl) hMpos.le
  linarith

theorem sum_biUnion_le_on {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → ℝ)
    (C : Finset κ) (t : κ → Finset ι) (hf : ∀ o ∈ C, ∀ x ∈ t o, 0 ≤ f x) :
    ∑ x ∈ C.biUnion t, f x ≤ ∑ o ∈ C, ∑ x ∈ t o, f x := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have ih' := ih (fun o ho => hf o (Finset.mem_insert_of_mem ho))
    have hu : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg (fun x hx => hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.1 hx).1)
      linarith
    linarith

/-- Per-vertex algebra for the final-root slack bound. -/
theorem vertex_bound {V : Type} [DecidableEq V] (w : V → ℝ) (v : V) (C : Finset V)
    (N : V → Finset V) (T : Finset V) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hv : 0 < w v)
    (hout : ∀ o ∈ C, ∀ u ∈ N o, u ∉ T → w u ≤ κ ^ 2 * w v)
    (hpos : ∀ o ∈ C, ∀ u ∈ N o, 0 ≤ w u)
    (hdisj : ∀ o ∈ C, ∀ o' ∈ C, o ≠ o' → ∀ u ∈ N o, u ∈ T → u ∉ N o')
    (Δ Ψ Q A : ℝ)
    (hΔ : Δ = w v ^ 2 + ∑ u ∈ C.biUnion N, w u ^ 2 - ∑ o ∈ C, w o ^ 2)
    (hΨ : Ψ = ∑ o ∈ C, ((w o - w v) ^ 2 + w v * ∑ u ∈ N o, w u - ∑ u ∈ N o, w u ^ 2))
    (hQ : Q ≤ (1 - κ) * ∑ o ∈ C, (w v + ∑ u ∈ N o, w u))
    (hA : A = ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u) :
    (1 / κ) * (w v - (∑ o ∈ C, w o ^ 2) / w v +
        (∑ u ∈ (C.biUnion N).filter (· ∉ T), w u ^ 2) / w v) ≤
      (Δ + Ψ) / w v - Q + ((1 - κ) / κ) * w v - κ * A := by
  set W := w v with hW
  set B := C.biUnion N with hBdef
  -- split sums over each N o into the parts inside and outside T
  have splitN : ∀ (g : V → ℝ) (o : V), ∑ u ∈ N o, g u =
      ∑ u ∈ (N o).filter (· ∈ T), g u + ∑ u ∈ (N o).filter (· ∉ T), g u :=
    fun g o => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have splitB : ∑ u ∈ B, w u ^ 2 =
      ∑ u ∈ B.filter (· ∈ T), w u ^ 2 + ∑ u ∈ B.filter (· ∉ T), w u ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- inside T: disjoint union
  have hBin : B.filter (· ∈ T) = C.biUnion (fun o => (N o).filter (· ∈ T)) := by
    ext u; simp [hBdef, Finset.mem_biUnion, Finset.mem_filter]; tauto
  have hpd : (C : Set V).PairwiseDisjoint (fun o => (N o).filter (· ∈ T)) := by
    intro o ho o' ho' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [Finset.mem_filter] at hu hu'
    exact hdisj o ho o' ho' hne u hu.1 hu.2 hu'.1
  have hin2 : ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u ^ 2 = ∑ u ∈ B.filter (· ∈ T), w u ^ 2 := by
    rw [hBin, Finset.sum_biUnion hpd]
  -- outside T
  have hBout : B.filter (· ∉ T) = C.biUnion (fun o => (N o).filter (· ∉ T)) := by
    ext u; simp [hBdef, Finset.mem_biUnion, Finset.mem_filter]; tauto
  have hterm : ∀ u ∈ B.filter (· ∉ T), (1 / κ - 1) * w u ^ 2 ≤ κ * W * w u - w u ^ 2 := by
    intro u hu
    rw [hBout, Finset.mem_biUnion] at hu
    obtain ⟨o, ho, hu⟩ := hu
    rw [Finset.mem_filter] at hu
    have h1 := hout o ho u hu.1 hu.2
    have h0 := hpos o ho u hu.1
    have : w u ^ 2 ≤ κ ^ 2 * W * w u := by nlinarith
    have e : (1 / κ - 1) * w u ^ 2 = w u ^ 2 / κ - w u ^ 2 := by ring
    rw [e]
    have : w u ^ 2 / κ ≤ κ * W * w u := by rw [div_le_iff₀ hκ0]; nlinarith
    linarith
  have hout2 : (1 / κ - 1) * ∑ u ∈ B.filter (· ∉ T), w u ^ 2 ≤
      ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), (κ * W * w u - w u ^ 2) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [hBout]
    refine sum_biUnion_le_on _ C _ (fun o ho u hu => ?_)
    rw [Finset.mem_filter] at hu
    have h1 := hout o ho u hu.1 hu.2
    have h0 := hpos o ho u hu.1
    have : κ ^ 2 * W ≤ κ * W := by nlinarith
    nlinarith
  -- named sums
  set in1 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u with hin1
  set out1 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), w u with hout1
  set in2 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u ^ 2 with hin2d
  set out2 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), w u ^ 2 with hout2d
  set Bout2 := ∑ u ∈ B.filter (· ∉ T), w u ^ 2 with hBout2
  set SC := ∑ o ∈ C, w o ^ 2 with hSC
  set WC := ∑ o ∈ C, w o with hWC
  set m : ℝ := (C.card : ℝ) with hm
  have hN1 : ∑ o ∈ C, ∑ u ∈ N o, w u = in1 + out1 := by
    rw [hin1, hout1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => splitN (fun u => w u) o)
  have hN2 : ∑ o ∈ C, ∑ u ∈ N o, w u ^ 2 = in2 + out2 := by
    rw [hin2d, hout2d, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => splitN (fun u => w u ^ 2) o)
  have hΨ' : Ψ = (SC - 2 * W * WC + m * W ^ 2) + W * (in1 + out1) - (in2 + out2) := by
    rw [hΨ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hN1, hN2]
    congr 2
    rw [hSC, hWC, hm, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => by push_cast; ring)
  have hΔ' : Δ = W ^ 2 + in2 + Bout2 - SC := by rw [hΔ, splitB, ← hin2]; ring
  have hQ' : Q ≤ (1 - κ) * (m * W + in1 + out1) := by
    rw [Finset.sum_add_distrib, hN1, Finset.sum_const, nsmul_eq_mul] at hQ
    linarith
  have hout2' : (1 / κ - 1) * Bout2 ≤ κ * W * out1 - out2 := by
    have : ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), (κ * W * w u - w u ^ 2) = κ * W * out1 - out2 := by
      rw [hout1, hout2d, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun o _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib])
    linarith
  have hCS : WC ^ 2 ≤ m * SC := sq_sum_le_card_mul_sum_sq
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hSC0 : 0 ≤ SC := Finset.sum_nonneg (fun o _ => sq_nonneg _)
  clear_value in1 out1 in2 out2 Bout2 SC WC m W B
  clear hterm hout2 splitB hin2 hBin hBout hpd hN1 hN2 hΨ hΔ hQ hin1 hout1 hin2d hout2d hBout2 hSC hWC hm
  -- the Cauchy–Schwarz/AM-GM step
  have hAM : 2 * κ * W * WC ≤ κ ^ 2 * m * W ^ 2 + SC := by
    rcases eq_or_lt_of_le hm0 with h0 | hpos'
    · have h2 : WC ^ 2 = 0 := by rw [← h0] at hCS; linarith [sq_nonneg WC]
      have : WC = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      rw [this, ← h0]; linarith
    · have key : m * (κ ^ 2 * m * W ^ 2 + SC - 2 * κ * W * WC) =
          (κ * m * W - WC) ^ 2 + (m * SC - WC ^ 2) := by ring
      have : 0 ≤ m * (κ ^ 2 * m * W ^ 2 + SC - 2 * κ * W * WC) := by
        rw [key]; nlinarith [sq_nonneg (κ * m * W - WC)]
      have := (mul_nonneg_iff_of_pos_left hpos').1 this
      linarith
  -- assemble, multiplying through by κ W > 0
  have hκW : 0 < κ * W := mul_pos hκ0 hv
  have hgoal : κ * W * ((1 / κ) * (W - SC / W + Bout2 / W)) ≤
      κ * W * ((Δ + Ψ) / W - Q + ((1 - κ) / κ) * W - κ * A) := by
    have e1 : κ * W * ((1 / κ) * (W - SC / W + Bout2 / W)) = W ^ 2 - SC + Bout2 := by
      field_simp
    have e2 : κ * W * ((Δ + Ψ) / W - Q + ((1 - κ) / κ) * W - κ * A) =
        κ * (Δ + Ψ) - κ * W * Q + (1 - κ) * W ^ 2 - κ ^ 2 * W * A := by
      field_simp
    rw [e1, e2, hΔ', hΨ', hA]
    have hQW : κ * W * Q ≤ κ * W * ((1 - κ) * (m * W + in1 + out1)) :=
      mul_le_mul_of_nonneg_left hQ' hκW.le
    have hO : κ * W * ((1 / κ - 1) * Bout2) ≤ κ * W * (κ * W * out1 - out2) :=
      mul_le_mul_of_nonneg_left hout2' hκW.le
    have e3 : κ * W * ((1 / κ - 1) * Bout2) = W * Bout2 - κ * W * Bout2 := by field_simp
    rw [e3] at hO
    nlinarith
  exact le_of_mul_le_mul_left hgoal hκW

end L32Alg


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L32Main
open L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

/-- blockers of `v` counted through its claw, excluding `v` itself -/
noncomputable def Bl (D : Analysis V) (v : V) : Finset V :=
  (claw D v).biUnion (fun o => neighbors D {o} (D.A \ {v}))

theorem v_not_mem_Bl (D : Analysis V) (v : V) : v ∉ Bl D v := by
  intro h
  simp only [Bl, Finset.mem_biUnion] at h
  obtain ⟨o, -, ho⟩ := h
  rw [mem_neighbors] at ho
  simp at ho

theorem exch_eq (D : Analysis V) (v : V) :
    exchangeSlack D v = D.w v ^ 2 + ∑ u ∈ Bl D v, D.w u ^ 2 - ∑ o ∈ claw D v, D.w o ^ 2 := by
  unfold exchangeSlack squareMass clawNeighborhood Bl
  have hd := v_not_mem_Bl D v
  unfold Bl at hd
  rw [Finset.sum_union (Finset.disjoint_singleton_left.2 hd), Finset.sum_singleton]

theorem le_radius (l : ℕ) (hl : 1 ≤ l) : l ≤ layerExchangeRadius l := by
  unfold layerExchangeRadius
  have h1 : 1 ≤ ∑ r ∈ Finset.range (2 * l - 1), (3 * l) ^ (2 * r) := by
    have : (0 : ℕ) ∈ Finset.range (2 * l - 1) := Finset.mem_range.2 (by omega)
    calc 1 = (3 * l) ^ (2 * 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun r => (3 * l) ^ (2 * r)) (fun _ _ => Nat.zero_le _) this
  have h2 : 9 * l ≤ (9 * l) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc l ≤ 9 * l := by omega
    _ ≤ (9 * l) ^ 3 := h2
    _ ≤ _ := Nat.le_mul_of_pos_right _ h1

theorem local_opt (D : Analysis V) (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (R : Finset V) (hRA : R ⊆ D.A) (hRs : R.card ≤ s) :
    squareMass D (jointClaw D R) ≤ squareMass D (jointNeighborhood D R) := by
  set JC := jointClaw D R with hJC
  set X := JC \ D.A with hX
  have hJCmem : ∀ o ∈ JC, ∃ u ∈ R, o ∈ claw D u := by
    intro o ho; simpa [hJC, jointClaw] using ho
  have hJCcard : JC.card ≤ 3 * R.card := by
    calc JC.card ≤ ∑ u ∈ R, (claw D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum (fun u hu => claw_card D hvalid (hRA hu))
      _ = 3 * R.card := by simp [mul_comm]
  have hXsub : X ⊆ Finset.univ \ D.A := by
    intro o ho; simp [hX] at ho ⊢; exact ho.2
  have hXO : X ⊆ D.O := by
    intro o ho
    obtain ⟨u, -, hou⟩ := hJCmem o (Finset.mem_sdiff.1 ho).1
    exact ((mem_claw D u o).1 hou).1
  have hXind : independent D X := fun x hx y hy hxy => hvalid.2.2.1 x (hXO hx) y (hXO hy) hxy
  have hXcard : X.card ≤ 3 * s := by
    have : X.card ≤ JC.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hloc := hlocal X hXsub hXind hXcard
  have hN : neighbors D X D.A ∪ (JC ∩ D.A) ⊆ jointNeighborhood D R := by
    intro y hy
    simp only [jointNeighborhood, Finset.mem_biUnion]
    rcases Finset.mem_union.1 hy with hy | hy
    · rw [mem_neighbors] at hy
      obtain ⟨hyA, hyX | ⟨x, hxX, hadj⟩⟩ := hy
      · exact absurd hyA (Finset.mem_sdiff.1 hyX).2
      · obtain ⟨u, huR, hxu⟩ := hJCmem x (Finset.mem_sdiff.1 hxX).1
        refine ⟨u, huR, ?_⟩
        simp only [clawNeighborhood, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_biUnion]
        by_cases hyu : y = u
        · exact Or.inl hyu
        · right
          refine ⟨x, hxu, ?_⟩
          rw [mem_neighbors]
          exact ⟨Finset.mem_sdiff.2 ⟨hyA, by simpa using hyu⟩, Or.inr ⟨x, by simp, hadj⟩⟩
    · obtain ⟨hyJC, hyA⟩ := Finset.mem_inter.1 hy
      obtain ⟨u, huR, hyu⟩ := hJCmem y hyJC
      have := claw_common D hvalid hyu hyA
      subst this
      exact ⟨y, huR, by simp [clawNeighborhood]⟩
  have hdisj : Disjoint (neighbors D X D.A) (JC ∩ D.A) := by
    rw [Finset.disjoint_left]
    intro y hy hy2
    obtain ⟨hyJC, hyA⟩ := Finset.mem_inter.1 hy2
    rw [mem_neighbors] at hy
    rcases hy.2 with hyX | ⟨x, hxX, hadj⟩
    · exact (Finset.mem_sdiff.1 hyX).2 hyA
    · obtain ⟨u, -, hyu⟩ := hJCmem y hyJC
      have hyO := ((mem_claw D u y).1 hyu).1
      exact hvalid.2.2.1 x (hXO hxX) y hyO (D.graph.ne_of_adj hadj) hadj
  have hsplit : squareMass D JC = squareMass D X + squareMass D (JC ∩ D.A) := by
    unfold squareMass
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter JC D.A), Finset.sdiff_union_inter]
  calc squareMass D JC = squareMass D X + squareMass D (JC ∩ D.A) := hsplit
    _ ≤ squareMass D (neighbors D X D.A) + squareMass D (JC ∩ D.A) := by linarith
    _ = squareMass D (neighbors D X D.A ∪ (JC ∩ D.A)) := by
        unfold squareMass; rw [Finset.sum_union hdisj]
    _ ≤ squareMass D (jointNeighborhood D R) := sqm_nonneg_mono D hN

/-- the subset inequality feeding the layer-cake lemma -/
theorem subset_ineq (D : Analysis V) (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s) :
    0 ≤ ∑ v ∈ U, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2) := by
  have hloc := local_opt D hvalid s hlocal U hUA hUs
  -- claws are disjoint
  have hpd : (U : Set V).PairwiseDisjoint (claw D) := by
    intro v _ v' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o h1 h2
    rw [mem_claw] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hJC : squareMass D (jointClaw D U) = ∑ v ∈ U, ∑ o ∈ claw D v, D.w o ^ 2 := by
    unfold squareMass jointClaw; rw [Finset.sum_biUnion hpd]
  have hsub : jointNeighborhood D U ⊆ U ∪ U.biUnion (fun v => (Bl D v).filter (· ∉ U)) := by
    intro y hy
    simp only [jointNeighborhood, Finset.mem_biUnion, clawNeighborhood, Finset.mem_union,
      Finset.mem_singleton] at hy
    obtain ⟨v, hvU, hy | hy⟩ := hy
    · subst hy; exact Finset.mem_union_left _ hvU
    · by_cases hyU : y ∈ U
      · exact Finset.mem_union_left _ hyU
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hvU, ?_⟩)
        rw [Finset.mem_filter]
        exact ⟨by simpa [Bl] using hy, hyU⟩
  have hJN : squareMass D (jointNeighborhood D U) ≤
      ∑ v ∈ U, D.w v ^ 2 + ∑ v ∈ U, ∑ t ∈ (Bl D v).filter (· ∉ U), D.w t ^ 2 := by
    unfold squareMass
    calc ∑ v ∈ jointNeighborhood D U, D.w v ^ 2
        ≤ ∑ v ∈ U ∪ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ v ∈ U, D.w v ^ 2 + ∑ v ∈ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 := by
          have := Finset.sum_union_inter (s₁ := U)
            (s₂ := U.biUnion (fun v => (Bl D v).filter (· ∉ U))) (f := fun v => D.w v ^ 2)
          have h0 : 0 ≤ ∑ v ∈ U ∩ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          linarith
      _ ≤ _ := by
          have := L32Alg.sum_biUnion_le_on (fun v => D.w v ^ 2) U
            (fun v => (Bl D v).filter (· ∉ U)) (fun _ _ _ _ => sq_nonneg _)
          linarith
  have hrw : ∀ v ∈ U, exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2 =
      D.w v ^ 2 + ∑ t ∈ (Bl D v).filter (· ∉ U), D.w t ^ 2 - ∑ o ∈ claw D v, D.w o ^ 2 := by
    intro v _
    rw [exch_eq, ← Finset.sum_filter_add_sum_filter_not (Bl D v) (· ∈ U)]
    ring
  rw [Finset.sum_congr rfl hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

theorem arcLayer_le (D : Analysis V) (e : V × V × V) : arcLayer D e ≤ 4 := by
  unfold arcLayer; split_ifs <;> norm_num

theorem mem_N (D : Analysis V) (o v u : V) :
    u ∈ neighbors D {o} (D.A \ {v}) ↔ u ∈ D.A ∧ u ≠ v ∧ (u = o ∨ D.graph.Adj o u) := by
  rw [mem_neighbors]; simp [and_assoc]

theorem nbr_mass (D : Analysis V) (o : V) (Y : Finset V) :
    mass D (neighbors D {o} Y) = ∑ y ∈ Y,
      if (y ∈ ({o} : Finset V) ∨ ∃ x ∈ ({o} : Finset V), D.graph.Adj x y) then D.w y else 0 := by
  unfold mass neighbors; rw [Finset.sum_filter]

theorem credit_le (D : Analysis V) (hvalid : ValidAnalysis D) (hparameters : LayerParameters D)
    (v o : V) (hvA : v ∈ D.A) :
    ∑ i ∈ Finset.range 3, (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) ≤
      (1 - D.threshold 2) * (D.w v + mass D (neighbors D {o} (D.A \ {v}))) := by
  obtain ⟨-, hth, hrec⟩ := hparameters
  have ht0 := hth 0 (by norm_num); have ht1 := hth 1 (by norm_num); have ht2 := hth 2 (by norm_num)
  have h1 : D.threshold 1 = D.threshold 0 ^ 2 := hrec 0 (by norm_num)
  have h2 : D.threshold 2 = D.threshold 1 ^ 2 := hrec 1 (by norm_num)
  have h01 : D.threshold 1 ≤ D.threshold 0 := by rw [h1]; nlinarith
  have h12 : D.threshold 2 ≤ D.threshold 1 := by rw [h2]; nlinarith
  set f : V → ℝ := fun y =>
    if (y ∈ ({o} : Finset V) ∨ ∃ x ∈ ({o} : Finset V), D.graph.Adj x y) then D.w y else 0 with hf
  have hf0 : ∀ y ∈ D.A, 0 ≤ f y := by
    intro y hy; simp only [hf]; split_ifs
    · exact (hvalid.1 y (Finset.mem_union_left _ hy)).le
    · exact le_refl _
  have hR21 := remaining_succ_subset D 1
  have hR32 := remaining_succ_subset D 2
  have hR1A := remaining_subset_A D 1
  have m2 : mass D (neighbors D {o} (layerClass D 2)) = ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    nbr_mass D o _
  have m3 : mass D (neighbors D {o} (layerClass D 3)) = ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    nbr_mass D o _
  have m4 : mass D (neighbors D {o} (layerClass D 4)) = ∑ y ∈ remaining D 3, f y :=
    nbr_mass D o _
  have mN : mass D (neighbors D {o} (D.A \ {v})) = ∑ y ∈ D.A \ {v}, f y := nbr_mass D o _
  have s1 := Finset.sum_sdiff (f := f) hR32
  have s2 := Finset.sum_sdiff (f := f) hR21
  have s3 := Finset.sum_sdiff (f := f) (Finset.singleton_subset_iff.2 hvA)
  have s4 : ∑ y ∈ remaining D 1, f y ≤ ∑ y ∈ D.A, f y :=
    Finset.sum_le_sum_of_subset_of_nonneg hR1A (fun y hy _ => hf0 y hy)
  have fv : f v ≤ D.w v := by
    simp only [hf]; split_ifs
    · exact le_refl _
    · exact (hvalid.1 v (Finset.mem_union_left _ hvA)).le
  have n2 : 0 ≤ ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (Finset.mem_sdiff.1 hy).1))
  have n3 : 0 ≤ ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (hR21 (Finset.mem_sdiff.1 hy).1)))
  have n4 : 0 ≤ ∑ y ∈ remaining D 3, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (hR21 (hR32 hy))))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [m2, m3, m4, mN]
  rw [Finset.sum_singleton] at s3
  have a2 : (1 - D.threshold 0) * ∑ y ∈ remaining D 1 \ remaining D 2, f y ≤
      (1 - D.threshold 2) * ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    mul_le_mul_of_nonneg_right (by linarith) n2
  have a3 : (1 - D.threshold 1) * ∑ y ∈ remaining D 2 \ remaining D 3, f y ≤
      (1 - D.threshold 2) * ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    mul_le_mul_of_nonneg_right (by linarith) n3
  have hk : 0 ≤ 1 - D.threshold 2 := by linarith [ht2.2]
  have tot : ∑ y ∈ remaining D 1 \ remaining D 2, f y + ∑ y ∈ remaining D 2 \ remaining D 3, f y
      + ∑ y ∈ remaining D 3, f y ≤ D.w v + ∑ y ∈ D.A \ {v}, f y := by linarith
  have := mul_le_mul_of_nonneg_left tot hk
  nlinarith

theorem per_vertex (D : Analysis V) (hvalid : ValidAnalysis D) (hparameters : LayerParameters D)
    (hgirth : FinalHighGirth D) (T : Finset V) (v0 : V) (hT : T = component D 3 D.A v0)
    (hTA : T ⊆ D.A) (hTcard : T.card < D.cutoff) (v : V) (hv : v ∈ T) :
    (1 / D.threshold 2) * (D.w v - (∑ o ∈ claw D v, D.w o ^ 2) / D.w v +
        (∑ u ∈ (Bl D v).filter (· ∉ T), D.w u ^ 2) / D.w v) ≤
      (exchangeSlack D v / D.w v + separationSlack D v / D.w v) -
        (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
          (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) +
        ((1 - D.threshold 2) / D.threshold 2) * D.w v -
        D.threshold 2 * ∑ o ∈ claw D v,
          ∑ u ∈ (neighbors D {o} (D.A \ {v})).filter (· ∈ T), D.w u := by
  have hvA := hTA hv
  have hwv : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have hpar := hparameters
  obtain ⟨-, hth, hrec⟩ := hparameters
  have hk := hth 2 (by norm_num)
  have h3 : D.threshold 3 = D.threshold 2 ^ 2 := hrec 2 (by norm_num)
  have hout : ∀ o ∈ claw D v, ∀ u ∈ neighbors D {o} (D.A \ {v}), u ∉ T →
      D.w u ≤ D.threshold 2 ^ 2 * D.w v := by
    intro o ho u hu huT
    by_contra hc
    rw [not_le] at hc
    have huA := ((mem_N D o v u).1 hu).1
    have hlt : D.threshold 3 < D.w u / D.w v := by rw [h3, lt_div_iff₀ hwv]; exact hc
    have he : (o, u, v) ∈ arcs D := by
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hvA, ho, hu⟩
    have hlay : arcLayer D (o, u, v) ≤ 3 := by
      unfold arcLayer; dsimp only
      split_ifs <;> norm_num
    have hlink : linked D 3 D.A v u := ⟨hvA, huA, (o, u, v), he, hlay, Or.inr ⟨rfl, rfl⟩⟩
    apply huT
    rw [hT] at hv ⊢
    simp only [component, Finset.mem_filter] at hv ⊢
    exact ⟨huA, hv.2.tail hlink⟩
  have hpos : ∀ o ∈ claw D v, ∀ u ∈ neighbors D {o} (D.A \ {v}), 0 ≤ D.w u := by
    intro o _ u hu
    exact (hvalid.1 u (Finset.mem_union_left _ ((mem_N D o v u).1 hu).1)).le
  have hdisj : ∀ o ∈ claw D v, ∀ o' ∈ claw D v, o ≠ o' → ∀ u ∈ neighbors D {o} (D.A \ {v}),
      u ∈ T → u ∉ neighbors D {o'} (D.A \ {v}) := by
    intro o ho o' ho' hne u hu huT hu'
    obtain ⟨huA, huv, hou⟩ := (mem_N D o v u).1 hu
    obtain ⟨-, -, hou'⟩ := (mem_N D o' v u).1 hu'
    have adj_of : ∀ p ∈ claw D v, (u = p ∨ D.graph.Adj p u) → D.graph.Adj p u ∧ D.graph.Adj p v := by
      intro p hp hpu
      have hpu' : D.graph.Adj p u := by
        rcases hpu with h | h
        · subst h; exact absurd (claw_common D hvalid hp huA) huv
        · exact h
      refine ⟨hpu', ?_⟩
      rcases (claw_adj D hvalid hp).2 with h | h
      · subst h; exact absurd hpu' (hvalid.2.1 p hvA u huA (Ne.symm huv))
      · exact h
    obtain ⟨hou1, hov1⟩ := adj_of o ho hou
    obtain ⟨hou2, hov2⟩ := adj_of o' ho' hou'
    have hcard2 : 2 ≤ T.card := by
      have : ({u, v} : Finset V) ⊆ T := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card this
      rw [Finset.card_pair huv] at h2; exact h2
    let P : D.graph.Walk v u :=
      SimpleGraph.Walk.cons hov1.symm (SimpleGraph.Walk.cons hou1 SimpleGraph.Walk.nil)
    let Q : D.graph.Walk v u :=
      SimpleGraph.Walk.cons hov2.symm (SimpleGraph.Walk.cons hou2 SimpleGraph.Walk.nil)
    have mkpath : ∀ p : V, ∀ (h1 : D.graph.Adj v p) (h2 : D.graph.Adj p u),
        (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
      intro p h1 h2
      have hvp : v ≠ p := D.graph.ne_of_adj h1
      have hpu : p ≠ u := D.graph.ne_of_adj h2
      simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_eq_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, true_and]
      exact ⟨hpu, fun h => h.elim hvp (fun h => huv h.symm)⟩
    have hPQ : P ≠ Q := by
      intro h
      have := congrArg SimpleGraph.Walk.support h
      simp [P, Q] at this
      exact hne this
    have hg := L42Aux.egirth_le_of_two_paths P Q (mkpath _ _ _) (mkpath _ _ _) hPQ
    have hPl : P.length + Q.length = 4 := rfl
    rw [hPl] at hg
    unfold FinalHighGirth at hgirth
    have := lt_of_lt_of_le hgirth hg
    have h4 : 2 * (D.cutoff - 1) < 4 := by exact_mod_cast this
    omega
  have hΨ : separationSlack D v = ∑ o ∈ claw D v, ((D.w o - D.w v) ^ 2 +
      D.w v * ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u -
      ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u ^ 2) := by
    unfold separationSlack mass squareMass; rfl
  have hQ : (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
          (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) ≤
      (1 - D.threshold 2) * ∑ o ∈ claw D v,
        (D.w v + ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun o _ => credit_le D hvalid hpar v o hvA)
  have := L32Alg.vertex_bound D.w v (claw D v) (fun o => neighbors D {o} (D.A \ {v})) T
    (D.threshold 2) hk.1 hk.2 hwv hout hpos hdisj _ _ _ _ (exch_eq D v) hΨ hQ rfl
  rw [add_div] at this
  exact this

theorem arcs_sum (D : Analysis V) (T : Finset V) (hTA : T ⊆ D.A) :
    ∑ e ∈ internalArcs D T 4, D.w e.2.1 =
      ∑ v ∈ T, ∑ o ∈ claw D v, ∑ u ∈ (neighbors D {o} (D.A \ {v})).filter (· ∈ T), D.w u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := internalArcs D T 4) (t := T)
    (g := fun e => e.2.2) (by
      intro e he; simp only [internalArcs, Finset.mem_filter] at he; exact he.2.2.1)]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.sum_fiberwise_of_maps_to (t := claw D v) (g := fun e => e.1) (by
      intro e he
      simp only [internalArcs, arcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he.2 ▸ he.1.1.2.1)]
  apply Finset.sum_congr rfl
  intro o ho
  have hset : ((internalArcs D T 4).filter (fun e => e.2.2 = v)).filter (fun e => e.1 = o) =
      ((neighbors D {o} (D.A \ {v})).filter (· ∈ T)).image (fun u => (o, u, v)) := by
    ext ⟨a, b, c⟩
    simp only [internalArcs, arcs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨-, -, hb⟩, hbT, -, -⟩, rfl⟩, rfl⟩
      exact ⟨b, ⟨hb, hbT⟩, rfl, rfl, rfl⟩
    · rintro ⟨u, ⟨hu, huT⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨⟨hTA hv, ho, hu⟩, huT, hv, arcLayer_le D _⟩, rfl⟩, rfl⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ h
  simp only [Prod.mk.injEq] at h
  exact h.2.1

theorem main {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V) (hvalid : ValidAnalysis D)
    (hparameters : LayerParameters D) (hgirth : FinalHighGirth D)
    (hlocal : SquareLocal D (layerExchangeRadius D.cutoff)) (T : Finset V)
    (hfinal : FinalComponent D T) :
    slackSum D T ≥ layerCredit D T + (rho (1 - D.threshold 2) - 3 * (1 - D.threshold 2)) * mass D T +
      D.threshold 2 * ∑ e ∈ internalArcs D T 4, D.w e.2.1 := by
  obtain ⟨v0, -, hT, hTA, hTcard⟩ := finalComponent_spec D hfinal
  have hpar := hparameters
  obtain ⟨hcut, hth, -⟩ := hparameters
  have hk := hth 2 (by norm_num)
  have hk0 := hk.1
  have hwpos : ∀ v ∈ T, 0 < D.w v := fun v hv => hvalid.1 v (Finset.mem_union_left _ (hTA hv))
  have hB : ∀ h ∈ T, ∀ t ∈ Bl D h, t ∈ T → D.w t ≤ D.w h := by
    intro h _ t ht _
    simp only [Bl, Finset.mem_biUnion] at ht
    obtain ⟨o, ho, hto⟩ := ht
    obtain ⟨hoO, hc⟩ := (mem_claw D h o).1 ho
    have := (hvalid.2.2.2.2.2 o hoO).2 t (by
      rw [mem_neighbors] at hto ⊢
      exact ⟨(Finset.mem_sdiff.1 hto.1).1, hto.2⟩)
    rwa [hc] at this
  have hrad : T.card ≤ layerExchangeRadius D.cutoff :=
    le_trans hTcard.le (le_radius D.cutoff (by omega))
  have hG : ∀ U ⊆ T, 0 ≤ ∑ v ∈ U, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2) :=
    fun U hU => subset_ineq D hvalid _ hlocal U (hU.trans hTA)
      ((Finset.card_le_card hU).trans hrad)
  have hlc := L32Alg.layer_cake T D.w (exchangeSlack D) (Bl D) hwpos hB hG
  have hpv := fun v hv => per_vertex D hvalid hpar hgirth T v0 hT hTA hTcard v hv
  have hsum := Finset.sum_le_sum hpv
  have hL : ∀ v ∈ T, (1 / D.threshold 2) * (D.w v - (∑ o ∈ claw D v, D.w o ^ 2) / D.w v +
        (∑ u ∈ (Bl D v).filter (· ∉ T), D.w u ^ 2) / D.w v) =
      (1 / D.threshold 2) * ((exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ T), D.w t ^ 2) / D.w v) := by
    intro v hv
    have hw := (hwpos v hv).ne'
    rw [exch_eq, ← Finset.sum_filter_add_sum_filter_not (Bl D v) (· ∈ T)]
    field_simp
    ring
  rw [Finset.sum_congr rfl hL, ← Finset.mul_sum] at hsum
  have hnn : 0 ≤ (1 / D.threshold 2) *
      ∑ v ∈ T, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ T), D.w t ^ 2) / D.w v :=
    mul_nonneg (by positivity) hlc
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hrho : rho (1 - D.threshold 2) - 3 * (1 - D.threshold 2) =
      -((1 - D.threshold 2) / D.threshold 2) := by
    unfold rho
    rw [show 1 - (1 - D.threshold 2) = D.threshold 2 by ring]
    ring
  rw [hrho, arcs_sum D T hTA]
  have e1 : slackSum D T = ∑ v ∈ T, (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := rfl
  have e2 : layerCredit D T = ∑ v ∈ T, ∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
      (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) := rfl
  have e3 : mass D T = ∑ v ∈ T, D.w v := rfl
  rw [e1, e2, e3]
  linarith

end L32Main


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace NFC2
open L46Aux L32Main

theorem blockers_eq_Bl {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V) (v : V) :
    blockers D v = Bl D v := by
  ext y
  simp only [blockers, Bl, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton, mem_neighbors]
  constructor
  · rintro ⟨⟨hyA, hy⟩, hyv⟩
    rcases hy with hy | ⟨o, ho, hadj⟩
    · exact ⟨y, hy, by simp [hyA, hyv]⟩
    · exact ⟨o, ho, by simp [hyA, hyv, hadj]⟩
  · rintro ⟨o, ho, h⟩
    obtain ⟨⟨hyA, hyv⟩, hy⟩ := h
    refine ⟨⟨hyA, ?_⟩, hyv⟩
    rcases hy with hy | ⟨x, hx, hadj⟩
    · subst hy; exact Or.inl ho
    · subst hx; exact Or.inr ⟨x, ho, hadj⟩

theorem layer_cake_main {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s) :
    ∑ v ∈ U, (∑ u ∈ blockers D v ∩ U, D.w u ^ 2) / D.w v ≤
      ∑ v ∈ U, exchangeSlack D v / D.w v := by
  have hwpos : ∀ v ∈ U, 0 < D.w v := fun v hv => hvalid.1 v (Finset.mem_union_left _ (hUA hv))
  have hB : ∀ h ∈ U, ∀ t ∈ Bl D h, t ∈ U → D.w t ≤ D.w h := by
    intro h _ t ht _
    simp only [Bl, Finset.mem_biUnion] at ht
    obtain ⟨o, ho, hto⟩ := ht
    obtain ⟨hoO, hc⟩ := (mem_claw D h o).1 ho
    have := (hvalid.2.2.2.2.2 o hoO).2 t (by
      rw [mem_neighbors] at hto ⊢
      exact ⟨(Finset.mem_sdiff.1 hto.1).1, hto.2⟩)
    rwa [hc] at this
  have hG : ∀ W ⊆ U, 0 ≤ ∑ v ∈ W, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ W), D.w t ^ 2) :=
    fun W hW => subset_ineq D hvalid _ hlocal W (hW.trans hUA) ((Finset.card_le_card hW).trans hUs)
  have hlc := L32Alg.layer_cake U D.w (exchangeSlack D) (Bl D) hwpos hB hG
  have heq : ∀ v ∈ U, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2) / D.w v =
      exchangeSlack D v / D.w v - (∑ u ∈ blockers D v ∩ U, D.w u ^ 2) / D.w v := by
    intro v _
    rw [blockers_eq_Bl, Finset.filter_mem_eq_inter, sub_div]
  rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib] at hlc
  linarith

end NFC2

theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s) :
    ∑ v ∈ U, (∑ u ∈ blockers D v ∩ U, D.w u ^ 2) / D.w v ≤
      ∑ v ∈ U, exchangeSlack D v / D.w v :=
  NFC2.layer_cake_main D hvalid s hlocal U hUA hUs
