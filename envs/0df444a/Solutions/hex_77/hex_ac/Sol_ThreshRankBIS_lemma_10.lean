-- Prove2me | solution 1 for ThreshRankBIS.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:46:00.325233+00:00
-- url     : https://prove2.me/submissions/488e1aac-5463-4ecd-9079-d392993b79ce

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Basic

end ThreshRankBIS.Dev.Basic
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L4
open ThreshRankBIS ThreshRankBIS.Dev.Basic

/-- assemble a vertex set from its two sides -/
def mk {n : ℕ} (A B : Finset (Fin n)) : Finset (V n) :=
  A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Comb
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_mk_inl {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : (Sum.inl x : V n) ∈ L4.mk A B ↔ x ∈ A := by
  simp [L4.mk]

theorem SA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    SA E A = L4.mk (closure E A) (nbhd E A) := rfl

end ThreshRankBIS.Dev.Comb
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec1
open ThreshRankBIS ThreshRankBIS.Dev.Basic
open scoped Classical

end ThreshRankBIS.Dev.Spec1
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec2
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1
open scoped Classical

end ThreshRankBIS.Dev.Spec2
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L5
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1 ThreshRankBIS.Dev.Comb
open scoped Classical

end ThreshRankBIS.Dev.L5
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L10
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Comb

def col {n : ℕ} (E : Fin n → Fin n → Bool) (y : Fin n) : Finset (Fin n) :=
  univ.filter (fun x => E x y = true)

def nbrX {n : ℕ} (E : Fin n → Fin n → Bool) (H : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun x => ∃ y ∈ H, E x y = true)

theorem mem_col {n : ℕ} (E : Fin n → Fin n → Bool) (y x : Fin n) : x ∈ col E y ↔ E x y = true := by
  simp [col]

theorem mem_nbrX {n : ℕ} (E : Fin n → Fin n → Bool) (H : Finset (Fin n)) (x : Fin n) :
    x ∈ nbrX E H ↔ ∃ y ∈ H, E x y = true := by simp [nbrX]

theorem nbrX_insert {n : ℕ} (E : Fin n → Fin n → Bool) (y : Fin n) (H : Finset (Fin n)) :
    nbrX E (insert y H) = nbrX E H ∪ col E y := by
  ext x; simp only [mem_nbrX, mem_union, mem_col, mem_insert]
  constructor
  · rintro ⟨z, hz | hz, hE⟩
    · subst hz; exact Or.inr hE
    · exact Or.inl ⟨z, hz, hE⟩
  · rintro (⟨z, hz, hE⟩ | hE)
    · exact ⟨z, Or.inr hz, hE⟩
    · exact ⟨y, Or.inl rfl, hE⟩

theorem card_step {n : ℕ} (E : Fin n → Fin n → Bool) (A' H : Finset (Fin n)) (y : Fin n) :
    #(A' ∩ nbrX E (insert y H)) = #(A' ∩ nbrX E H) + #(col E y ∩ (A' \ nbrX E H)) := by
  rw [nbrX_insert, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  · rw [disjoint_left]; intro x hx hx'
    simp only [mem_inter, mem_sdiff] at hx hx'; tauto

theorem greedy {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hd : 1 ≤ d)
    (A A' : Finset (Fin n)) (hA : IsClosedLeft E A) (t r : ℕ)
    (ht : #(nbhd E A) = #A + t) (hr : #(symmDiff A A') ≤ r) :
    ∃ H : Finset (Fin n), d * #H ≤ 2 * r ∧
      univ.filter (fun y => d ≤ 2 * #(col E y ∩ (A' \ nbrX E H))) ⊆ nbhd E A ∧
      #(nbhd E A \ univ.filter (fun y => d ≤ 2 * #(col E y ∩ (A' \ nbrX E H)))) ≤ 2 * (t + r) := by
  classical
  set W := nbhd E A with hW
  have hcolcard : ∀ y, #(col E y) = d := fun y => hreg.2 y
  -- the candidate sets
  set S : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter
      (fun H => Disjoint H W ∧ d * #H ≤ 2 * #(A' ∩ nbrX E H)) with hS
  have hSne : S.Nonempty := ⟨∅, by simp [hS]⟩
  obtain ⟨H, hHS, hHmax⟩ := Finset.exists_max_image S (fun H => #H) hSne
  simp only [hS, mem_filter, mem_univ, true_and] at hHS
  obtain ⟨hHW, hHinv⟩ := hHS
  set D := A' \ nbrX E H with hD
  -- A ∩ nbrX H = ∅
  have hAN : Disjoint A (nbrX E H) := by
    rw [disjoint_left]; intro x hx hx'
    rw [mem_nbrX] at hx'
    obtain ⟨y, hy, hE⟩ := hx'
    have : y ∈ W := by rw [hW, Dev.L4.mem_nbhd]; exact ⟨x, hx, hE⟩
    exact (disjoint_left.1 hHW) hy this
  have hsub : A' ∩ nbrX E H ⊆ A' \ A := by
    intro x hx
    simp only [mem_inter, mem_sdiff] at hx ⊢
    exact ⟨hx.1, fun h => (disjoint_left.1 hAN) h hx.2⟩
  have hAA' : #(A' \ A) ≤ r := le_trans (card_le_card (by
    intro x hx; simp only [mem_sdiff] at hx; rw [mem_symmDiff]; exact Or.inr hx)) hr
  have hHcard : d * #H ≤ 2 * r := by
    have := card_le_card hsub
    omega
  -- maximality
  have hF0W : univ.filter (fun y => d ≤ 2 * #(col E y ∩ D)) ⊆ W := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_contra hyW
    have hyH : y ∉ H := by
      intro hyH
      have : col E y ∩ D = ∅ := by
        ext x; simp only [mem_inter, hD, mem_sdiff, mem_col, mem_nbrX]
        constructor
        · rintro ⟨hE, _, hn⟩; exact (hn ⟨y, hyH, hE⟩).elim
        · simp
      rw [this] at hy; simp at hy; omega
    have hmem : insert y H ∈ S := by
      simp only [hS, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [disjoint_insert_left]; exact ⟨hyW, hHW⟩
      · rw [card_step, card_insert_of_notMem hyH]
        rw [mul_add, mul_one]; nlinarith [hHinv, hy]
    have := hHmax _ hmem
    rw [card_insert_of_notMem hyH] at this
    omega
  refine ⟨H, hHcard, hF0W, ?_⟩
  set F0 := univ.filter (fun y => d ≤ 2 * #(col E y ∩ D)) with hF0
  -- |A \ D| ≤ r
  have hAD : #(A \ D) ≤ r := by
    refine le_trans (card_le_card ?_) hr
    intro x hx
    rw [mem_sdiff] at hx
    have hxA' : x ∉ A' := fun h => hx.2 (by
      simp only [hD, mem_sdiff]; exact ⟨h, fun h' => (disjoint_left.1 hAN) hx.1 h'⟩)
    rw [mem_symmDiff]; left; exact ⟨hx.1, hxA'⟩
  -- edge counting
  have hcoldec : ∀ y, #(col E y ∩ D) + #(col E y \ D) = d := by
    intro y; rw [add_comm, card_sdiff_add_card_inter, hcolcard]
  have hrow : ∀ x, #(univ.filter (fun y => E x y = true)) = d := fun x => hreg.1 x
  have hbip : ∀ B : Finset (Fin n), ∑ y ∈ W, #(col E y ∩ B) = ∑ x ∈ B, #(W.filter (fun y => E x y = true)) := by
    intro B
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := B)
      (fun y x => E x y = true)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; ext x; simp [mem_col, and_comm]
  have hA_rows : ∀ x ∈ A, #(W.filter (fun y => E x y = true)) = d := by
    intro x hx
    rw [← hrow x]; congr 1
    ext y; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [hW, Dev.L4.mem_nbhd]; exact ⟨x, hx, h⟩, h⟩
  have ha : ∑ y ∈ W, #(col E y ∩ A) = d * #A := by
    rw [hbip, Finset.sum_congr rfl hA_rows]; simp [mul_comm]
  have hb : ∑ y ∈ W, #(col E y ∩ (A \ D)) ≤ d * #(A \ D) := by
    rw [hbip]
    calc ∑ x ∈ A \ D, #(W.filter (fun y => E x y = true)) ≤ ∑ x ∈ A \ D, d := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← hrow x]; exact card_le_card (filter_subset_filter _ (subset_univ _))
      _ = d * #(A \ D) := by simp [mul_comm]
  have hcolA : ∀ y, #(col E y \ A) + #(col E y ∩ A) = d := by
    intro y; rw [card_sdiff_add_card_inter, hcolcard]
  have hc : ∑ y ∈ W, #(col E y \ A) = d * t := by
    have h1 : ∑ y ∈ W, (#(col E y \ A) + #(col E y ∩ A)) = ∑ y ∈ W, d :=
      Finset.sum_congr rfl fun y _ => hcolA y
    rw [Finset.sum_add_distrib, ha] at h1
    simp only [Finset.sum_const, smul_eq_mul] at h1
    have : #W * d = d * #W := mul_comm _ _
    have h2 : d * #W = d * #A + d * t := by rw [hW, ht]; ring
    omega
  have hd1 : ∀ y, #(col E y \ D) ≤ #(col E y \ A) + #(col E y ∩ (A \ D)) := by
    intro y
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
    by_cases hxA : x ∈ A
    · right; exact ⟨hx.1, hxA, hx.2⟩
    · left; exact ⟨hx.1, hxA⟩
  have htot : ∑ y ∈ W, #(col E y \ D) ≤ d * t + d * #(A \ D) := by
    calc ∑ y ∈ W, #(col E y \ D) ≤ ∑ y ∈ W, (#(col E y \ A) + #(col E y ∩ (A \ D))) :=
          Finset.sum_le_sum fun y _ => hd1 y
      _ = d * t + ∑ y ∈ W, #(col E y ∩ (A \ D)) := by rw [Finset.sum_add_distrib, hc]
      _ ≤ d * t + d * #(A \ D) := by omega
  have hlow : d * #(W \ F0) ≤ 2 * ∑ y ∈ W, #(col E y \ D) := by
    calc d * #(W \ F0) = ∑ y ∈ W \ F0, d := by simp [mul_comm]
      _ ≤ ∑ y ∈ W \ F0, 2 * #(col E y \ D) := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [mem_sdiff, hF0] at hy
          have h1 := hcoldec y
          have h2 : ¬ d ≤ 2 * #(col E y ∩ D) := fun h => hy.2 (by simp [h])
          omega
      _ = 2 * ∑ y ∈ W \ F0, #(col E y \ D) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ y ∈ W, #(col E y \ D) := by
          have := Finset.sum_le_sum_of_subset (f := fun y => #(col E y \ D)) (sdiff_subset (s := W) (t := F0))
          omega
  have hfin : d * #(W \ F0) ≤ d * (2 * (t + r)) := by
    have : d * #(A \ D) ≤ d * r := Nat.mul_le_mul_left d hAD
    nlinarith [hlow, htot, this]
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

theorem card_small_sets (n m : ℕ) :
    #((univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ m)) ≤
      ∑ j ∈ range (min n m + 1), n.choose j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun H : Finset (Fin n) => #H) (t := range (min n m + 1))]
  · refine Finset.sum_le_sum fun j _ => ?_
    have : ((univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ m)).filter (fun H => #H = j) ⊆
        powersetCard j (univ : Finset (Fin n)) := by
      intro H hH
      simp only [mem_filter, mem_univ, true_and] at hH
      rw [mem_powersetCard]; exact ⟨subset_univ _, hH.2⟩
    refine le_trans (card_le_card this) ?_
    rw [card_powersetCard]; simp
  · intro H hH
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hH
    simp only [Finset.mem_coe, mem_range]
    have : #H ≤ n := by simpa using card_le_univ H
    omega

theorem lemma_10 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (ρ : ℝ) (𝒞 : Finset (Finset (V n)))
    (h7 : SatisfiesEq7 ρ E 𝒞) (t : ℕ) :
    ∃ Ft : Finset (Finset (Fin n)),
      #Ft ≤ #𝒞 * ∑ j ∈ range (min n (2 * (kappa ρ * (t + 1)) / d) + 1), n.choose j ∧
      ∀ A : Finset (Fin n), IsClosedLeft E A → deficit E A = t →
        ∃ F0 ∈ Ft, F0 ⊆ nbhd E A ∧ #(nbhd E A \ F0) ≤ 2 * (t + kappa ρ * (t + 1)) := by
  classical
  set m := 2 * (kappa ρ * (t + 1)) / d with hm
  set Hs := (univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ m) with hHs
  refine ⟨(𝒞 ×ˢ Hs).image (fun p => univ.filter
      (fun y => d ≤ 2 * #(col E y ∩ (leftPart p.1 \ nbrX E p.2)))), ?_, ?_⟩
  · refine le_trans card_image_le ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ (card_small_sets n m)
  · intro A hA hdef
    have hcl : closure E A = A := hA
    have ht : #(nbhd E A) = #A + t := by
      unfold deficit at hdef; rw [hcl] at hdef; omega
    obtain ⟨C, hC, hCle⟩ := h7 A hA
    rw [hdef] at hCle
    have hCle' : #(symmDiff (SA E A) C) ≤ kappa ρ * (t + 1) := by
      have : ((#(symmDiff (SA E A) C) : ℕ) : ℝ) ≤ ((kappa ρ * (t + 1) : ℕ) : ℝ) := by
        push_cast; simpa using hCle
      exact_mod_cast this
    have hsd : #(symmDiff A (leftPart C)) ≤ #(symmDiff (SA E A) C) := by
      rw [← card_map (Function.Embedding.inl : Fin n ↪ V n)]
      refine card_le_card ?_
      intro v hv
      simp only [mem_map, Function.Embedding.inl_apply] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      simp only [mem_symmDiff, SA_eq_mk, mem_mk_inl, hcl, leftPart, mem_filter, mem_univ, true_and] at hx ⊢
      exact hx
    obtain ⟨H, hH1, hH2, hH3⟩ := greedy E hreg hd A (leftPart C) hA t (kappa ρ * (t + 1)) ht
      (hsd.trans hCle')
    refine ⟨_, ?_, hH2, hH3⟩
    rw [mem_image]
    refine ⟨(C, H), ?_, rfl⟩
    rw [mem_product]
    refine ⟨hC, ?_⟩
    show H ∈ Hs
    rw [hHs, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [hm, Nat.le_div_iff_mul_le (by omega)]
    linarith

end ThreshRankBIS.Dev.L10
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS

theorem chk_lemma_10 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (𝒞 : Finset (Finset (V n)))
    (h7 : SatisfiesEq7 ρ E 𝒞) (t : ℕ) :
    ∃ Ft : Finset (Finset (Fin n)),
      #Ft ≤ #𝒞 * ∑ j ∈ range (min n (2 * (kappa ρ * (t + 1)) / d) + 1), n.choose j ∧
      ∀ A : Finset (Fin n), IsClosedLeft E A → deficit E A = t →
        ∃ F0 ∈ Ft, F0 ⊆ nbhd E A ∧ #(nbhd E A \ F0) ≤ 2 * (t + kappa ρ * (t + 1)) :=
  Dev.L10.lemma_10 E hreg hd ρ 𝒞 h7 t

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_10 := @ThreshRankBIS.chk_lemma_10
