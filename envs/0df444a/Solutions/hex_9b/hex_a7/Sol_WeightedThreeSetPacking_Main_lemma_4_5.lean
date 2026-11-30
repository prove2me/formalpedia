-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:19.849858+00:00
-- url     : https://prove2.me/submissions/47e46277-57db-44b2-9f30-5a2ad4bd1a68

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis
import Theorems.hex_77.hex_b7.Thm_WeightedThreeSetPacking_Main_lemma_4_6
import Theorems.hex_1a.hex_b7.Thm_WeightedThreeSetPacking_Main_appendix_C_singleton_check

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

namespace L45Aux
variable {V : Type} [Fintype V] [DecidableEq V]
open L46Aux

/-- Padding the blockers into `2m` coordinates bounds `betaMinimum` by the blocker mass. -/
theorem betaMinimum_le (m : ℕ) (S : ℝ) (B : Finset V) (z : V → ℝ) (hB : B.card ≤ 2 * m)
    (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ q) (hS : S ≤ ∑ u ∈ B, z u ^ 2) :
    betaMinimum m S ≤ ∑ u ∈ B, z u := by
  classical
  let e := B.equivFin
  let Z : Fin (2 * m) → ℝ := fun i =>
    if h : (i : ℕ) < B.card then z (e.symm ⟨i, h⟩) else 0
  have hsum : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ i, g (Z i) = ∑ u ∈ B, g (z u) := by
    intro g hg
    rw [← Finset.sum_coe_sort B, ← e.symm.sum_comp]
    have : ∀ i : Fin (2 * m), g (Z i) =
        if h : (i : ℕ) < B.card then g (z (e.symm ⟨i, h⟩)) else 0 := by
      intro i; simp only [Z]; split_ifs <;> simp [hg]
    simp_rw [this]
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun i _ => (⟨i.1.1, (Finset.mem_filter.1 i.2).2⟩ : Fin B.card)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i _ j _ hij
      apply Subtype.ext; apply Fin.ext
      simpa using congrArg Fin.val hij
    · intro j _
      refine ⟨⟨⟨j.1, by omega⟩, by simp⟩, by simp, ?_⟩
      rfl
    · intro i _; rfl
  have hfeas : cappedFeasible m S Z := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Z]; split_ifs
      · exact hz _ (Finset.coe_mem _)
      · exact ⟨le_refl _, by rw [q]; positivity⟩
    · rw [hsum (fun t => t ^ 2) (by norm_num)]; exact hS
  have hmem : (∑ u ∈ B, z u) ∈
      {b | ∃ z : Fin (2*m) → ℝ, cappedFeasible m S z ∧ b = ∑ i, z i} :=
    ⟨Z, hfeas, (hsum id rfl).symm⟩
  refine csInf_le ⟨0, ?_⟩ hmem
  rintro b ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg (fun i _ => (hy.1 i).1)

end L45Aux

open L46Aux L45Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hparameters : FixedParameters D) (hgirth : FinalHighGirth D)
    (hlocal : SquareLocal D s₀) (v : V) (hfinal : FinalComponent D {v}) :
    (exchangeSlack D v + separationSlack D v) / D.w v + a * residual D v ≥
      layerCredit D {v} + (c - 3 * delta) * D.w v := by
  obtain ⟨v0, -, -, hTA, -⟩ := finalComponent_spec D hfinal
  have hvA : v ∈ D.A := hTA (Finset.mem_singleton_self v)
  have hW : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have ha : a = 5433 / 10000 := rfl
  have hc : c = 773 / 1250 := rfl
  have hd : delta = 1 - a := rfl
  have hmle := claw_card D hvalid hvA
  rcases Nat.eq_zero_or_pos (claw D v).card with h0 | hpos
  · -- empty claw
    have hcl : claw D v = ∅ := Finset.card_eq_zero.1 h0
    have hE : exchangeSlack D v = D.w v ^ 2 := by
      simp [exchangeSlack, clawNeighborhood, hcl, squareMass]
    have hP : separationSlack D v = 0 := by simp [separationSlack, hcl]
    have hR : residual D v = 0 := by
      simp [WeightedThreeSetPacking.Main.residual, hcl, mass, WeightedThreeSetPacking.Main.neighbors]
    have hQ : layerCredit D {v} = 0 := by simp [layerCredit, hcl]
    rw [hE, hP, hR, hQ, add_zero, pow_two, mul_div_assoc, div_self hW.ne', mul_one]
    rw [hd, ha, hc]; nlinarith
  · have h46 := lemma_4_6 D hvalid hparameters hgirth hlocal v hfinal ⟨hpos, hmle⟩
    simp only [] at h46
    obtain ⟨hid, ⟨hQ, hres⟩, ⟨-, -, hBcard, hz⟩, ⟨hS, -, hSfeas⟩⟩ := h46
    set m := (claw D v).card with hm
    set W := D.w v
    set x := normalizedTalonMass D v with hx
    set B := blockers D v with hB
    set z := normalizedBlocker D v with hzdef
    set r := incidence D v with hr
    set β := blockerMass D v with hβ
    have hβB : β = ∑ u ∈ B, z u := rfl
    -- every blocker meets some talon
    have hr1 : ∀ u ∈ B, 1 ≤ r u := by
      intro u hu
      rw [hB, blockers, Finset.mem_sdiff, mem_neighbors] at hu
      obtain ⟨⟨huA, h | ⟨o, ho, hadj⟩⟩, huv⟩ := hu
      · exact absurd (claw_common D hvalid h huA) (by simpa using huv)
      · simp only [hr, incidence]
        exact Finset.card_pos.2 ⟨o, Finset.mem_filter.2 ⟨ho, hadj⟩⟩
    have hx0 : 0 ≤ x := by
      simp only [hx, normalizedTalonMass]
      refine Finset.sum_nonneg (fun o ho => div_nonneg ?_ hW.le)
      exact (hvalid.1 o (Finset.mem_union_right _ ((mem_claw D v o).1 ho).1)).le
    have hβmin : betaMinimum m (requiredSquareMass m x) ≤ β :=
      betaMinimum_le m _ B z hBcard (fun u hu => ⟨(hz u hu).1.le, (hz u hu).2.1⟩) hS
    have hC := appendix_C_singleton_check m ⟨hpos, hmle⟩ x hx0 hSfeas
    have hmax : max (betaMinimum m (requiredSquareMass m x)) (x - 1) ≤ max β (x - 1) :=
      max_le_max hβmin le_rfl
    -- the blocker correction term is nonnegative
    have hqa : q < a := by rw [ha]; norm_num [q, a]
    have hcorr : 0 ≤ ∑ u ∈ B, ((r u : ℝ) - 1) * (z u * (a - z u)) := by
      refine Finset.sum_nonneg (fun u hu => mul_nonneg ?_ (mul_nonneg (hz u hu).1.le ?_))
      · have := hr1 u hu; have : (1 : ℝ) ≤ r u := by exact_mod_cast this
        linarith
      · linarith [(hz u hu).2.1]
    have hsplit : ∑ u ∈ B, ((r u : ℝ) * z u - ((r u : ℝ) - 1) * (z u) ^ 2)
        - delta * ∑ u ∈ B, (r u : ℝ) * z u
        = a * β + ∑ u ∈ B, ((r u : ℝ) - 1) * (z u * (a - z u)) := by
      rw [hβB]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hd]; ring
    have hmaxeq : β + max (x - 1 - β) 0 = max β (x - 1) := by
      rcases le_total (x - 1 - β) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    -- normalized inequality
    have hnorm : c ≤ (exchangeSlack D v + separationSlack D v) / W ^ 2
        + a * max (x - 1 - β) 0 - delta * ((m : ℝ) + ∑ u ∈ B, (r u : ℝ) * z u) + 3 * delta := by
      rw [hid]
      have : (m : ℝ) + 1 - 2 * x + ∑ u ∈ B, ((r u : ℝ) * z u - ((r u : ℝ) - 1) * z u ^ 2)
          + a * max (x - 1 - β) 0 - delta * ((m : ℝ) + ∑ u ∈ B, (r u : ℝ) * z u) + 3 * delta
          = (m : ℝ) + 1 - 2 * x + (3 - (m : ℝ)) * (1 - a) + a * max β (x - 1)
            + ∑ u ∈ B, ((r u : ℝ) - 1) * (z u * (a - z u)) := by
        rw [← hmaxeq]
        have := hsplit
        rw [hd] at this ⊢
        linarith
      rw [this]
      have : a * max (betaMinimum m (requiredSquareMass m x)) (x - 1) ≤ a * max β (x - 1) :=
        mul_le_mul_of_nonneg_left hmax (by rw [ha]; norm_num)
      linarith
    -- denormalize
    have hresW : residual D v = W * max (x - 1 - β) 0 := by
      rw [← hres]; field_simp
    have hQW : layerCredit D {v} ≤ W * (delta * ((m : ℝ) + ∑ u ∈ B, (r u : ℝ) * z u)) := by
      have := (div_le_iff₀ hW).1 hQ; linarith
    have hLW : (exchangeSlack D v + separationSlack D v) / W =
        W * ((exchangeSlack D v + separationSlack D v) / W ^ 2) := by
      field_simp
    rw [hLW, hresW, ge_iff_le]
    have := mul_le_mul_of_nonneg_left hnorm hW.le
    nlinarith
