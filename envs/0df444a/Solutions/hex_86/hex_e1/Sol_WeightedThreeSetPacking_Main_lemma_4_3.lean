-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:59.963364+00:00
-- url     : https://prove2.me/submissions/12d2f50d-0dbc-4ab4-a280-c4a7c587acaf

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

open L46Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) (hgirth : FinalHighGirth D)
    (T : Finset V) (hfinal : FinalComponent D T)
    (hlocal : SquareLocal D s₀)
    (hnonsingleton : 2 ≤ T.card) :
    ∀ R, ConnectedSubtree D T R →
      squareMass D (jointClaw D R) ≤ squareMass D (jointNeighborhood D R) := by
  intro R hR
  obtain ⟨v, hv, -, hTA, hTcard⟩ := finalComponent_spec D hfinal
  rw [hparameters.1] at hTcard
  obtain ⟨-, hRT, -⟩ := hR
  have hRA := hRT.trans hTA
  have hRcard : R.card ≤ 6 := by have := Finset.card_le_card hRT; omega
  set JC := jointClaw D R with hJC
  set X := JC \ D.A with hX
  have hJCmem : ∀ o ∈ JC, ∃ u ∈ R, o ∈ claw D u := by
    intro o ho; simpa [hJC, jointClaw] using ho
  have hJCcard : JC.card ≤ 18 := by
    calc JC.card ≤ ∑ u ∈ R, (claw D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum (fun u hu => claw_card D hvalid (hRA hu))
      _ = 3 * R.card := by simp [mul_comm]
      _ ≤ 18 := by omega
  have hXsub : X ⊆ Finset.univ \ D.A := by
    intro o ho; simp [hX] at ho ⊢; exact ho.2
  have hXO : X ⊆ D.O := by
    intro o ho
    obtain ⟨u, -, hou⟩ := hJCmem o (Finset.mem_sdiff.1 ho).1
    exact ((mem_claw D u o).1 hou).1
  have hXind : independent D X := fun x hx y hy hxy => hvalid.2.2.1 x (hXO hx) y (hXO hy) hxy
  have hXcard : X.card ≤ 3 * s₀ :=
    (Finset.card_le_card Finset.sdiff_subset).trans (hJCcard.trans s0_ge)
  have hloc := hlocal X hXsub hXind hXcard
  -- neighbors of X lie in the joint neighborhood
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
