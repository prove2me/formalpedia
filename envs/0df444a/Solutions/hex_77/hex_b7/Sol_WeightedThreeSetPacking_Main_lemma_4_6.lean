-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:05:03.914883+00:00
-- url     : https://prove2.me/submissions/eba08a46-9417-4bfe-854a-9beb847042c3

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


variable {V : Type} [Fintype V] [DecidableEq V]

/-- The secondary neighborhood of a talon. -/
noncomputable abbrev N' (D : Analysis V) (v o : V) : Finset V := neighbors D {o} (D.A \ {v})

theorem nbr_insert (D : Analysis V) (hvalid : ValidAnalysis D) {v o : V}
    (ho : o ∈ claw D v) :
    neighbors D {o} D.A = insert v (N' D v o) ∧ v ∉ N' D v o := by
  have hc := claw_adj D hvalid ho
  refine ⟨?_, ?_⟩
  · ext y
    simp only [N', mem_neighbors, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
      exists_eq_left]
    constructor
    · rintro ⟨hy, h⟩
      by_cases hyv : y = v
      · exact Or.inl hyv
      · exact Or.inr ⟨⟨hy, hyv⟩, h⟩
    · rintro (rfl | ⟨⟨hy, -⟩, h⟩)
      · exact ⟨hc.1, hc.2.imp (fun h => h.symm) id⟩
      · exact ⟨hy, h⟩
  · simp [N', mem_neighbors]

theorem blockers_eq (D : Analysis V) (v : V) :
    blockers D v = (claw D v).biUnion (N' D v) := by
  ext y
  simp only [blockers, N', mem_neighbors, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_biUnion, exists_eq_left]
  constructor
  · rintro ⟨⟨hy, h | ⟨x, hx, hadj⟩⟩, hyv⟩
    · exact ⟨y, h, ⟨hy, hyv⟩, Or.inl rfl⟩
    · exact ⟨x, hx, ⟨hy, hyv⟩, Or.inr hadj⟩
  · rintro ⟨o, ho, ⟨hy, hyv⟩, h | h⟩
    · subst h; exact ⟨⟨hy, Or.inl ho⟩, hyv⟩
    · exact ⟨⟨hy, Or.inr ⟨o, ho, h⟩⟩, hyv⟩

theorem nbrs_claw_eq (D : Analysis V) (hvalid : ValidAnalysis D) {v : V}
    (hne : (claw D v).Nonempty) :
    neighbors D (claw D v) D.A = insert v (blockers D v) ∧ v ∉ blockers D v := by
  refine ⟨?_, by simp [blockers]⟩
  obtain ⟨o0, ho0⟩ := hne
  have hc := claw_adj D hvalid ho0
  ext y
  simp only [blockers, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro h; by_cases hyv : y = v
    · exact Or.inl hyv
    · exact Or.inr ⟨h, hyv⟩
  · rintro (rfl | ⟨h, -⟩)
    · rw [mem_neighbors]
      rcases hc.2 with h | h
      · exact ⟨hc.1, Or.inl (h ▸ ho0)⟩
      · exact ⟨hc.1, Or.inr ⟨o0, ho0, h⟩⟩
    · exact h

theorem mem_N'_iff (D : Analysis V) (hvalid : ValidAnalysis D) {v o u : V}
    (ho : o ∈ claw D v) (hu : u ∈ blockers D v) :
    u ∈ N' D v o ↔ D.graph.Adj o u := by
  have huA : u ∈ D.A ∧ u ≠ v := by
    simp only [blockers, Finset.mem_sdiff, Finset.mem_singleton, mem_neighbors] at hu
    exact ⟨hu.1.1, hu.2⟩
  simp only [N', mem_neighbors, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h | ⟨x, hx, h⟩⟩
    · subst h
      exact absurd (claw_common D hvalid ho huA.1) huA.2
    · subst hx; exact h
  · intro h; exact ⟨⟨huA.1, huA.2⟩, Or.inr ⟨o, by simp, h⟩⟩

theorem double_count (D : Analysis V) (hvalid : ValidAnalysis D) (v : V)
    {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ o ∈ claw D v, ∑ u ∈ N' D v o, f u =
      ∑ u ∈ blockers D v, incidence D v u • f u := by
  have hsub : ∀ o ∈ claw D v, N' D v o ⊆ blockers D v := by
    intro o ho; rw [blockers_eq]; exact Finset.subset_biUnion_of_mem _ ho
  calc ∑ o ∈ claw D v, ∑ u ∈ N' D v o, f u
      = ∑ o ∈ claw D v, ∑ u ∈ blockers D v, if u ∈ N' D v o then f u else 0 := by
        refine Finset.sum_congr rfl (fun o ho => ?_)
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (hsub o ho)]
    _ = ∑ u ∈ blockers D v, ∑ o ∈ claw D v, if u ∈ N' D v o then f u else 0 :=
        Finset.sum_comm
    _ = ∑ u ∈ blockers D v, incidence D v u • f u := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, incidence]
        congr 2
        exact Finset.filter_congr (fun o ho => mem_N'_iff D hvalid ho hu)

theorem a_le_kappa : ∀ i ≤ 2, a ≤ kappa i := by
  have ha0 : (0:ℝ) ≤ a := by norm_num [a]
  have ha1 : a ≤ 1 := by norm_num [a]
  have h1 : a ≤ Real.sqrt a := by
    rw [Real.le_sqrt ha0 ha0]; nlinarith
  intro i hi
  interval_cases i
  · exact h1.trans (by
      show Real.sqrt a ≤ Real.sqrt (Real.sqrt a)
      exact Real.sqrt_le_sqrt h1)
  · exact h1
  · exact le_refl _


theorem partA (D : Analysis V) (hvalid : ValidAnalysis D) {v : V} (hvA : v ∈ D.A)
    (hCne : (claw D v).Nonempty) :
    (exchangeSlack D v + separationSlack D v) / D.w v ^ 2 =
      ((claw D v).card : ℝ) + 1 - 2 * normalizedTalonMass D v +
        ∑ u ∈ blockers D v, ((incidence D v u : ℝ) * normalizedBlocker D v u -
          ((incidence D v u : ℝ) - 1) * normalizedBlocker D v u ^ 2) := by
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have hW0 : D.w v ≠ 0 := hW.ne'
  have hvB := (nbrs_claw_eq D hvalid hCne).2
  have hdc : ∀ f : V → ℝ, ∑ o ∈ claw D v, ∑ u ∈ N' D v o, f u =
      ∑ u ∈ blockers D v, (incidence D v u : ℝ) * f u := by
    intro f; rw [double_count D hvalid v f]; simp [nsmul_eq_mul]
  have hx : normalizedTalonMass D v * D.w v = ∑ o ∈ claw D v, D.w o := by
    unfold normalizedTalonMass; rw [← Finset.sum_div, div_mul_cancel₀ _ hW0]
  have hclawN : clawNeighborhood D v = insert v (blockers D v) := by
    rw [clawNeighborhood, blockers_eq]; rfl
  have hΔ : exchangeSlack D v = D.w v ^ 2 + ∑ u ∈ blockers D v, D.w u ^ 2 -
      ∑ o ∈ claw D v, D.w o ^ 2 := by
    unfold exchangeSlack squareMass; rw [hclawN, Finset.sum_insert hvB]
  have hΨ : separationSlack D v =
      ∑ o ∈ claw D v, D.w o ^ 2 - 2 * D.w v * ∑ o ∈ claw D v, D.w o +
        ((claw D v).card : ℝ) * D.w v ^ 2 +
        D.w v * ∑ u ∈ blockers D v, (incidence D v u : ℝ) * D.w u -
        ∑ u ∈ blockers D v, (incidence D v u : ℝ) * D.w u ^ 2 := by
    unfold separationSlack
    have e1 := hdc (fun u => D.w u)
    have e2 := hdc (fun u => D.w u ^ 2)
    simp only [mass, squareMass]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
    have hexp : ∀ o, (D.w o - D.w v) ^ 2 = D.w o ^ 2 - 2 * D.w v * D.w o + D.w v ^ 2 :=
      fun o => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
      nsmul_eq_mul]
  have hsumW : (∑ u ∈ blockers D v, ((incidence D v u : ℝ) * normalizedBlocker D v u -
      ((incidence D v u : ℝ) - 1) * normalizedBlocker D v u ^ 2)) * D.w v ^ 2 =
      D.w v * ∑ u ∈ blockers D v, (incidence D v u : ℝ) * D.w u -
        ∑ u ∈ blockers D v, (incidence D v u : ℝ) * D.w u ^ 2 +
        ∑ u ∈ blockers D v, D.w u ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold normalizedBlocker; field_simp; ring
  rw [div_eq_iff (pow_ne_zero 2 hW0)]
  linear_combination hΔ + hΨ - hsumW + 2 * D.w v * hx

theorem inner_bound (D : Analysis V) (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) {v o : V} (ho : o ∈ claw D v) :
    ∑ i ∈ Finset.range 3,
      (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) ≤
      delta * (D.w v + mass D (N' D v o)) := by
  have hwpos : ∀ u ∈ D.A, 0 < D.w u := fun u hu => hvalid.1 u (Finset.mem_union_left _ hu)
  have hkap : ∀ i ≤ 2, 1 - D.threshold i ≤ delta := by
    intro i hi
    rw [hparameters.2 i (by omega), delta]
    linarith [a_le_kappa i hi]
  have hR32 := remaining_succ_subset D 2
  have hR21 := remaining_succ_subset D 1
  have hR1A := remaining_subset_A D 1
  set g : V → ℝ := fun y => if y = o ∨ D.graph.Adj o y then D.w y else 0 with hg
  have hmassg : ∀ L : Finset V, mass D (neighbors D {o} L) = ∑ y ∈ L, g y := by
    intro L
    unfold mass neighbors
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [hg]
  have hgnn : ∀ y ∈ D.A, 0 ≤ g y := by
    intro y hy; simp only [hg]; split_ifs
    · exact (hwpos y hy).le
    · exact le_refl _
  have hM : ∀ L : Finset V, L ⊆ D.A → 0 ≤ mass D (neighbors D {o} L) := by
    intro L hL; rw [hmassg]; exact Finset.sum_nonneg (fun y hy => hgnn y (hL hy))
  have hL2 : layerClass D 2 ⊆ D.A := by
    simp only [layerClass]; exact Finset.sdiff_subset.trans hR1A
  have hL3 : layerClass D 3 ⊆ D.A := by
    simp only [layerClass]; exact Finset.sdiff_subset.trans (hR21.trans hR1A)
  have hL4 : layerClass D 4 ⊆ D.A := by
    simp only [layerClass]; exact hR32.trans (hR21.trans hR1A)
  have m2 := hM _ hL2
  have m3 := hM _ hL3
  have m4 := hM _ hL4
  have hsum3 : mass D (neighbors D {o} (layerClass D 2)) +
      mass D (neighbors D {o} (layerClass D 3)) +
      mass D (neighbors D {o} (layerClass D 4)) ≤ D.w v + mass D (N' D v o) := by
    rw [hmassg, hmassg, hmassg]
    simp only [layerClass]
    rw [add_assoc, Finset.sum_sdiff hR32, Finset.sum_sdiff hR21]
    have : D.w v + mass D (N' D v o) = mass D (neighbors D {o} D.A) := by
      rw [(nbr_insert D hvalid ho).1]; simp only [mass]
      rw [Finset.sum_insert (nbr_insert D hvalid ho).2]
    rw [this, hmassg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hR1A (fun y hy _ => hgnn y hy)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have k0 := hkap 0 (by norm_num)
  have k1 := hkap 1 (by norm_num)
  have k2 := hkap 2 (by norm_num)
  norm_num only at m2 m3 m4 ⊢
  have hδ : (0:ℝ) ≤ delta := by norm_num [delta, a]
  nlinarith [mul_le_mul_of_nonneg_left hsum3 hδ, mul_le_mul_of_nonneg_right k0 m2,
    mul_le_mul_of_nonneg_right k1 m3, mul_le_mul_of_nonneg_right k2 m4]

theorem partB1 (D : Analysis V) (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) {v : V} (hvA : v ∈ D.A) :
    layerCredit D {v} / D.w v ≤
      delta * (((claw D v).card : ℝ) +
        ∑ u ∈ blockers D v, (incidence D v u : ℝ) * normalizedBlocker D v u) := by
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have hdc : ∀ f : V → ℝ, ∑ o ∈ claw D v, ∑ u ∈ N' D v o, f u =
      ∑ u ∈ blockers D v, (incidence D v u : ℝ) * f u := by
    intro f; rw [double_count D hvalid v f]; simp [nsmul_eq_mul]
  set P1 := ∑ u ∈ blockers D v, (incidence D v u : ℝ) * D.w u with hP1
  have hLC : layerCredit D {v} ≤ delta * (((claw D v).card : ℝ) * D.w v + P1) := by
    unfold layerCredit
    rw [Finset.sum_singleton]
    calc _ ≤ ∑ o ∈ claw D v, delta * (D.w v + mass D (N' D v o)) :=
          Finset.sum_le_sum (fun o ho => inner_bound D hvalid hparameters ho)
      _ = delta * (((claw D v).card : ℝ) * D.w v + P1) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 2
        have := hdc (fun u => D.w u)
        simpa [mass] using this
  have hP1z : ∑ u ∈ blockers D v, (incidence D v u : ℝ) * normalizedBlocker D v u =
      P1 / D.w v := by
    rw [hP1, Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold normalizedBlocker; ring
  rw [hP1z, div_le_iff₀ hW]
  have : delta * (((claw D v).card : ℝ) + P1 / D.w v) * D.w v =
      delta * (((claw D v).card : ℝ) * D.w v + P1) := by
    field_simp
  rw [this]; exact hLC

theorem partB2 (D : Analysis V) (hvalid : ValidAnalysis D) {v : V} (hvA : v ∈ D.A)
    (hCne : (claw D v).Nonempty) :
    WeightedThreeSetPacking.Main.residual D v / D.w v =
      max (normalizedTalonMass D v - 1 - blockerMass D v) 0 := by
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  obtain ⟨hNC, hvB⟩ := nbrs_claw_eq D hvalid hCne
  unfold WeightedThreeSetPacking.Main.residual
  rw [← max_div_div_right hW.le, zero_div, hNC]
  congr 1
  unfold normalizedTalonMass blockerMass normalizedBlocker mass
  rw [Finset.sum_insert hvB, ← Finset.sum_div, ← Finset.sum_div]
  field_simp
  ring

theorem partC (D : Analysis V) (hvalid : ValidAnalysis D) (v : V) :
    (∀ o ∈ claw D v, (neighbors D {o} (D.A \ {v})).card ≤ 2) ∧
      (∑ u ∈ blockers D v, incidence D v u) ≤ 2 * (claw D v).card ∧
      (blockers D v).card ≤ 2 * (claw D v).card := by
  have hcard2 : ∀ o ∈ claw D v, (N' D v o).card ≤ 2 := by
    intro o ho
    have h3 := hvalid.2.2.2.1 o ((mem_claw D v o).1 ho).1
    rw [(nbr_insert D hvalid ho).1, Finset.card_insert_of_notMem (nbr_insert D hvalid ho).2] at h3
    omega
  have hsumr : ∑ u ∈ blockers D v, incidence D v u = ∑ o ∈ claw D v, (N' D v o).card := by
    have := double_count D hvalid v (fun _ => (1 : ℕ))
    simp only [smul_eq_mul, mul_one, Finset.sum_const] at this
    rw [← this]
  have hsum2m : ∑ o ∈ claw D v, (N' D v o).card ≤ 2 * (claw D v).card := by
    calc _ ≤ ∑ _o ∈ claw D v, 2 := Finset.sum_le_sum hcard2
      _ = 2 * (claw D v).card := by simp [mul_comm]
  refine ⟨hcard2, hsumr ▸ hsum2m, ?_⟩
  rw [blockers_eq]; exact Finset.card_biUnion_le.trans hsum2m

theorem partZ (D : Analysis V) (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) {v : V} (hvA : v ∈ D.A)
    (hcompA : component D 3 D.A v = {v}) :
    ∀ u ∈ blockers D v, 0 < normalizedBlocker D v u ∧ normalizedBlocker D v u ≤ q := by
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  intro u hu
  have huA : u ∈ D.A ∧ u ≠ v := by
    simp only [blockers, Finset.mem_sdiff, Finset.mem_singleton, mem_neighbors] at hu
    exact ⟨hu.1.1, hu.2⟩
  refine ⟨div_pos (hvalid.1 u (Finset.mem_union_left _ huA.1)) hW, ?_⟩
  by_contra hlt
  push Not at hlt
  rw [blockers_eq, Finset.mem_biUnion] at hu
  obtain ⟨o, ho, huo⟩ := hu
  have he : (o, u, v) ∈ arcs D := by
    simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvA, ho, huo⟩
  have hlayer : arcLayer D (o, u, v) ≤ 3 := by
    have h3 : D.threshold 3 = q := by rw [hparameters.2 3 le_rfl]; rfl
    unfold normalizedBlocker at hlt
    have hlt' : D.threshold 3 < D.w u / D.w v := by rw [h3]; exact hlt
    unfold arcLayer
    simp only [hlt', if_true]
    split_ifs <;> norm_num
  have hlink : linked D 3 D.A v u := ⟨hvA, huA.1, (o, u, v), he, hlayer, Or.inr ⟨rfl, rfl⟩⟩
  have humem : u ∈ component D 3 D.A v := by
    simp only [component, Finset.mem_filter]
    exact ⟨huA.1, Relation.ReflTransGen.single hlink⟩
  rw [hcompA, Finset.mem_singleton] at humem
  exact huA.2 humem

theorem partD (D : Analysis V) (hvalid : ValidAnalysis D) (hlocal : SquareLocal D s₀)
    {v : V} (hvA : v ∈ D.A) (hm : 1 ≤ (claw D v).card ∧ (claw D v).card ≤ 3) :
    normalizedTalonMass D v ^ 2 / ((claw D v).card : ℝ) - 1 ≤
      ∑ u ∈ blockers D v, normalizedBlocker D v u ^ 2 := by
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have hW0 : D.w v ≠ 0 := hW.ne'
  have hCne : (claw D v).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hNC, hvB⟩ := nbrs_claw_eq D hvalid hCne
  have hCO : ∀ o ∈ claw D v, o ∈ D.O := fun o ho => ((mem_claw D v o).1 ho).1
  have hzsq : ∑ u ∈ blockers D v, normalizedBlocker D v u ^ 2 =
      (∑ u ∈ blockers D v, D.w u ^ 2) / D.w v ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold normalizedBlocker; rw [div_pow]
  have hQ2nn : 0 ≤ ∑ u ∈ blockers D v, D.w u ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmpos : (0 : ℝ) < (claw D v).card := by exact_mod_cast (by omega : 0 < (claw D v).card)
  rw [hzsq]
  by_cases hcommon : ∃ o ∈ claw D v, o ∈ D.A
  · obtain ⟨o, ho, hoA⟩ := hcommon
    have hov := claw_common D hvalid ho hoA
    subst hov
    have hvO := hCO _ ho
    have hCeq : claw D o = {o} := by
      ext o'
      simp only [Finset.mem_singleton]
      constructor
      · intro ho'
        rcases (claw_adj D hvalid ho').2 with h | h
        · exact h
        · exact absurd h (hvalid.2.2.1 o' (hCO o' ho') o hvO (D.graph.ne_of_adj h))
      · rintro rfl; exact ho
    have hx1 : normalizedTalonMass D o = 1 := by
      unfold normalizedTalonMass; rw [hCeq, Finset.sum_singleton, div_self hW0]
    rw [hx1, hCeq, Finset.card_singleton]
    norm_num
    positivity
  · push Not at hcommon
    have hCsub : claw D v ⊆ Finset.univ \ D.A := by
      intro o ho; simp [hcommon o ho]
    have hCind : independent D (claw D v) :=
      fun x hx y hy hxy => hvalid.2.2.1 x (hCO x hx) y (hCO y hy) hxy
    have hCcard : (claw D v).card ≤ 3 * s₀ := by have := s0_ge; omega
    have hloc := hlocal _ hCsub hCind hCcard
    simp only [squareMass] at hloc
    rw [hNC, Finset.sum_insert hvB] at hloc
    have hCS : (∑ o ∈ claw D v, D.w o) ^ 2 ≤
        ((claw D v).card : ℝ) * ∑ o ∈ claw D v, D.w o ^ 2 := sq_sum_le_card_mul_sum_sq
    have hx : normalizedTalonMass D v * D.w v = ∑ o ∈ claw D v, D.w o := by
      unfold normalizedTalonMass; rw [← Finset.sum_div, div_mul_cancel₀ _ hW0]
    set xx := normalizedTalonMass D v
    set S1 := ∑ o ∈ claw D v, D.w o
    set S2 := ∑ o ∈ claw D v, D.w o ^ 2
    set Q2 := ∑ u ∈ blockers D v, D.w u ^ 2
    have h1 : xx ^ 2 / ((claw D v).card : ℝ) ≤ S2 / D.w v ^ 2 := by
      rw [div_le_div_iff₀ hmpos (by positivity)]
      have : xx ^ 2 * D.w v ^ 2 = S1 ^ 2 := by rw [← hx]; ring
      nlinarith
    have h2 : S2 / D.w v ^ 2 ≤ 1 + Q2 / D.w v ^ 2 := by
      rw [div_le_iff₀ (by positivity), add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
      exact hloc
    linarith

theorem final_singleton_spec (D : Analysis V) {v : V} (hfinal : FinalComponent D {v}) :
    v ∈ D.A ∧ component D 3 D.A v = {v} := by
  obtain ⟨v', hv'3, hT, -, -⟩ := finalComponent_spec D hfinal
  have hv'A : v' ∈ D.A := remaining_subset_A D 3 hv'3
  have hv'mem : v' ∈ component D 3 D.A v' := by
    simp only [component, Finset.mem_filter]; exact ⟨hv'A, Relation.ReflTransGen.refl⟩
  rw [← hT, Finset.mem_singleton] at hv'mem
  subst hv'mem
  exact ⟨hv'A, hT.symm⟩

end L46Aux

open L46Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) (hgirth : FinalHighGirth D)
    (hlocal : SquareLocal D s₀) (v : V) (hfinal : FinalComponent D {v})
    (hm : 1 ≤ (claw D v).card ∧ (claw D v).card ≤ 3) :
    let m := (claw D v).card
    let W := D.w v
    let x := normalizedTalonMass D v
    let B := blockers D v
    let z := normalizedBlocker D v
    let r := incidence D v
    (exchangeSlack D v + separationSlack D v) / W^2 =
      (m : ℝ) + 1 - 2*x + ∑ u ∈ B, ((r u : ℝ)*z u - ((r u : ℝ)-1)*(z u)^2) ∧
    (layerCredit D {v} / W ≤ delta * ((m : ℝ) + ∑ u ∈ B, (r u : ℝ)*z u) ∧
      WeightedThreeSetPacking.Main.residual D v / W = max (x - 1 - blockerMass D v) 0) ∧
    ((∀ o ∈ claw D v, (neighbors D {o} (D.A \ {v})).card ≤ 2) ∧
      (∑ u ∈ B, r u) ≤ 2*m ∧ B.card ≤ 2*m ∧
      ∀ u ∈ B, 0 < z u ∧ z u ≤ q ∧ q = a^2 ∧ q < a) ∧
    (requiredSquareMass m x ≤ (∑ u ∈ B, (z u)^2) ∧
      0 ≤ requiredSquareMass m x ∧ requiredSquareMass m x ≤ 2*(m : ℝ)*q^2) := by
  intro m W x B z r
  obtain ⟨hvA, hcompA⟩ := final_singleton_spec D hfinal
  have hCne : (claw D v).Nonempty := Finset.card_pos.1 (by omega)
  have hZ := partZ D hvalid hparameters hvA hcompA
  have hC := partC D hvalid v
  have hD1 := partD D hvalid hlocal hvA hm
  have hqa : q < a := by norm_num [q, a]
  have hzsum : ∑ u ∈ blockers D v, normalizedBlocker D v u ^ 2 ≤
      2 * ((claw D v).card : ℝ) * q ^ 2 := by
    calc _ ≤ ∑ _u ∈ blockers D v, q ^ 2 := Finset.sum_le_sum (fun u hu =>
            pow_le_pow_left₀ (hZ u hu).1.le (hZ u hu).2 2)
      _ = ((blockers D v).card : ℝ) * q ^ 2 := by simp
      _ ≤ 2 * ((claw D v).card : ℝ) * q ^ 2 := by
          gcongr; exact_mod_cast hC.2.2
  refine ⟨partA D hvalid hvA hCne, ⟨partB1 D hvalid hparameters hvA,
    partB2 D hvalid hvA hCne⟩, ⟨hC.1, hC.2.1, hC.2.2,
    fun u hu => ⟨(hZ u hu).1, (hZ u hu).2, rfl, hqa⟩⟩,
    max_le hD1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), le_max_right _ _,
    max_le (hD1.trans hzsum) (by positivity)⟩
