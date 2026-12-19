-- Prove2me | solution 1 for MixedPB.threshold_value_is_first_greedy_pick
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:03.050481+00:00
-- url     : https://prove2.me/submissions/26f44464-1f34-43db-b9a0-948050d90093

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB.ThrGreedyLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

abbrev GStep (I : Instance n P) (B : ℝ) (A A' : Finset P) : Prop :=
  ∃ p, MaxSupportAffordable I B A p ∧ A' = insert p A

lemma costSet_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => (I.cost_pos p).le

lemma costSet_insert (I : Instance n P) {S : Finset P} {p : P} (h : p ∉ S) :
    costSet I (insert p S) = costSet I S + I.cost p := by
  rw [costSet, Finset.sum_insert h, add_comm]; rfl

/-- Invariant 1: selected projects dominate every project that is still affordable. -/
lemma inv1 (I : Instance n P) (B : ℝ) (S : Finset P)
    (h : Relation.ReflTransGen (GStep I B) ∅ S) :
    ∀ q, q ∉ S → costSet I S + I.cost q ≤ B →
      ∀ r ∈ S, (supporters I q).card ≤ (supporters I r).card := by
  induction h with
  | refl => intro q _ _ r hr; simp at hr
  | @tail S S' _ hstep ih =>
    obtain ⟨p, ⟨⟨hpS, _⟩, hmax⟩, rfl⟩ := hstep
    intro q hq hqa r hr
    have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
    have hqa' : costSet I S + I.cost q ≤ B := by
      have := costSet_mono I (Finset.subset_insert p S); linarith
    rcases Finset.mem_insert.1 hr with rfl | hrS
    · exact hmax q ⟨hqS, hqa'⟩
    · exact ih q hqS hqa' r hrS

/-- Invariant 2: with distinct support sizes, if `y` would still fit after the selected
projects of larger support, then every selected project has larger support than `y`. -/
lemma inv2 (I : Instance n P) (B : ℝ)
    (hdist : ∀ p q, (supporters I p).card = (supporters I q).card → p = q) (S : Finset P)
    (h : Relation.ReflTransGen (GStep I B) ∅ S) :
    ∀ y, y ∉ S →
      costSet I (S.filter fun r => (supporters I y).card < (supporters I r).card) + I.cost y ≤ B →
      ∀ r ∈ S, (supporters I y).card < (supporters I r).card := by
  induction h with
  | refl => intro y _ _ r hr; simp at hr
  | @tail S S' _ hstep ih =>
    obtain ⟨p, ⟨⟨hpS, _⟩, hmax⟩, rfl⟩ := hstep
    intro y hy hya
    have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
    have hyp : y ≠ p := fun h => hy (h ▸ Finset.mem_insert_self p S)
    have hsub : (S.filter fun r => (supporters I y).card < (supporters I r).card) ⊆
        ((insert p S).filter fun r => (supporters I y).card < (supporters I r).card) :=
      Finset.filter_subset_filter _ (Finset.subset_insert p S)
    have ihS := ih y hyS (by have := costSet_mono I hsub; linarith)
    rcases lt_or_gt_of_ne (fun h => hyp (hdist y p h)) with hlt | hgt
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hrS
      · exact hlt
      · exact ihS r hrS
    · exfalso
      have hfilt : (S.filter fun r => (supporters I y).card < (supporters I r).card) = S :=
        Finset.filter_true_of_mem ihS
      have hpnot : ¬ (supporters I y).card < (supporters I p).card := by omega
      have heq : ((insert p S).filter fun r => (supporters I y).card < (supporters I r).card) =
          S.filter fun r => (supporters I y).card < (supporters I r).card := by
        rw [Finset.filter_insert, if_neg hpnot]
      rw [heq, hfilt] at hya
      have := hmax y ⟨hyS, hya⟩
      omega

end MixedPB.ThrGreedyLemma

open MixedPB MixedPB.ThrGreedyLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P) (hP₀ : costSet I P₀ ≤ B_MES)
    (hdist : ∀ p q, projectValue I I.cost p = projectValue I I.cost q → p = q)
    (S : Finset P)
    (hrun : Relation.ReflTransGen
      (fun A A' => ∃ p, MaxSupportAffordable I B_MES A p ∧ A' = insert p A) ∅ S)
    (hS : S ⊆ P₀) (x : P) (hx : x ∉ P₀) (hxS : MaxSupportAffordable I B_MES S x) :
    IsThresholdValue I I.cost B_MES P₀ (projectValue I I.cost x) := by
  have hv : ∀ p, projectValue I I.cost p = (supporters I p).card := fun p => by
    unfold projectValue; field_simp [(I.cost_pos p).ne']
  have hdc : ∀ p q, (supporters I p).card = (supporters I q).card → p = q := fun p q h =>
    hdist p q (by rw [hv, hv, h])
  have hrun' : Relation.ReflTransGen (GStep I B_MES) ∅ S := hrun
  obtain ⟨⟨hxS', hxa⟩, hxmax⟩ := hxS
  -- U(x) = S
  have hU : upperContour I I.cost P₀ x = S := by
    ext p
    simp only [upperContour, Finset.mem_filter, hv, Nat.cast_le]
    constructor
    · rintro ⟨hp0, hle⟩
      by_contra hpS
      have hpa : costSet I S + I.cost p ≤ B_MES := by
        have : insert p S ⊆ P₀ := Finset.insert_subset hp0 hS
        have := costSet_mono I this
        rw [costSet_insert I hpS] at this; linarith
      have := hxmax p ⟨hpS, hpa⟩
      have hpx := hdc p x (le_antisymm this hle)
      exact hx (hpx ▸ hp0)
    · intro hpS
      exact ⟨hS hpS, inv1 I B_MES S hrun' x hxS' hxa p hpS⟩
  have hel : ThresholdEligible I I.cost B_MES P₀ x := ⟨hx, by rw [hU]; exact hxa⟩
  refine Or.inr ⟨⟨x, hel, rfl⟩, fun y ⟨hy0, hya⟩ => ?_⟩
  rw [hv, hv, Nat.cast_le]
  by_contra hlt
  push Not at hlt
  have hyS : y ∉ S := fun h => hy0 (hS h)
  have hsub : (S.filter fun r => (supporters I y).card < (supporters I r).card) ⊆
      upperContour I I.cost P₀ y := by
    intro r hr
    rw [Finset.mem_filter] at hr
    simp only [upperContour, Finset.mem_filter, hv, Nat.cast_le]
    exact ⟨hS hr.1, hr.2.le⟩
  have hall := inv2 I B_MES hdc S hrun' y hyS (by have := costSet_mono I hsub; linarith)
  have hfilt : (S.filter fun r => (supporters I y).card < (supporters I r).card) = S :=
    Finset.filter_true_of_mem hall
  rw [hfilt] at hsub
  have hya' : costSet I S + I.cost y ≤ B_MES := by have := costSet_mono I hsub; linarith
  have := hxmax y ⟨hyS, hya'⟩
  omega
