-- Prove2me | solution 1 for LinearPathTuran.Exact.ekr_r_intersecting
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T18:44:00.723802+00:00
-- url     : https://prove2.me/submissions/82277e8b-6f97-44d7-b439-3efe905a0b14

import Mathlib

namespace EKRrAux
open Finset

lemma card_star {n k : ℕ} (R : Finset (Fin n)) (hRk : #R ≤ k) :
    #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) =
      (n - #R).choose (k - #R) := by
  have hdisj : ∀ B : Finset (Fin n), B ⊆ univ \ R → Disjoint B R := fun B hB =>
    disjoint_of_subset_left hB sdiff_disjoint
  have : ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A) =
      ((univ \ R).powersetCard (k - #R)).image (fun B => B ∪ R) := by
    ext A
    simp only [mem_filter, mem_powersetCard, mem_image, subset_univ, true_and]
    constructor
    · rintro ⟨hA, hRA⟩
      refine ⟨A \ R, ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩, sdiff_union_of_subset hRA⟩
      rw [card_sdiff_of_subset hRA, hA]
    · rintro ⟨B, ⟨hB, hBc⟩, rfl⟩
      refine ⟨?_, subset_union_right⟩
      rw [card_union_of_disjoint (hdisj B hB)]
      omega
  rw [this, card_image_of_injOn, card_powersetCard, ← compl_eq_univ_sdiff, card_compl,
    Fintype.card_fin]
  intro B₁ hB₁ B₂ hB₂ h
  rw [mem_coe, mem_powersetCard] at hB₁ hB₂
  have e1 : (B₁ ∪ R) \ R = B₁ := union_sdiff_cancel_right (hdisj B₁ hB₁.1)
  have e2 : (B₂ ∪ R) \ R = B₂ := union_sdiff_cancel_right (hdisj B₂ hB₂.1)
  simp only at h
  rw [← e1, ← e2, h]

lemma key_subset {n k r : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (hF : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k)
    (hI : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B))
    (A : Finset (Fin n)) (hA : A ∈ 𝓕)
    (C : Finset (Fin n) → Finset (Fin n))
    (hC : ∀ R, #R = r → C R ∈ 𝓕 ∧ ¬ R ⊆ C R) :
    𝓕 ⊆ (A.powersetCard r).biUnion (fun R => (C R \ R).biUnion
        (fun x => ((univ : Finset (Fin n)).powersetCard k).filter (fun B => insert x R ⊆ B))) := by
  intro B hB
  obtain ⟨R, hRAB, hR⟩ := exists_subset_card_eq (hI A hA B hB)
  have hCR := hC R hR
  have hBC := hI B hB (C R) hCR.1
  have hx : ∃ x ∈ C R \ R, x ∈ B := by
    by_contra hne
    push Not at hne
    have h1 : B ∩ C R ⊆ R ∩ C R := by
      intro y hy
      rw [mem_inter] at hy ⊢
      refine ⟨?_, hy.2⟩
      by_contra hyR
      exact hne y (mem_sdiff.2 ⟨hy.2, hyR⟩) hy.1
    have h2 : R ∩ C R ⊂ R :=
      ⟨inter_subset_left, fun h => hCR.2 (h.trans inter_subset_right)⟩
    have := card_le_card h1
    have := card_lt_card h2
    omega
  obtain ⟨x, hx, hxB⟩ := hx
  simp only [mem_biUnion, mem_filter, mem_powersetCard]
  refine ⟨R, ⟨hRAB.trans inter_subset_left, hR⟩, x, hx, ?_,
    insert_subset hxB (hRAB.trans inter_subset_right)⟩
  have := hF hB
  rw [mem_powersetCard] at this
  exact this

lemma key_card {n k r : ℕ} (hrk : r < k) (𝓕 : Finset (Finset (Fin n)))
    (hF : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k)
    (hI : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B))
    (A : Finset (Fin n)) (hA : A ∈ 𝓕)
    (C : Finset (Fin n) → Finset (Fin n))
    (hC : ∀ R, #R = r → C R ∈ 𝓕 ∧ ¬ R ⊆ C R) :
    #𝓕 ≤ k.choose r * (k * (n - (r + 1)).choose (k - (r + 1))) := by
  have hAk : #A = k := (mem_powersetCard.1 (hF hA)).2
  calc #𝓕 ≤ _ := card_le_card (key_subset 𝓕 hF hI A hA C hC)
  _ ≤ _ := card_biUnion_le
  _ ≤ ∑ R ∈ A.powersetCard r, k * (n - (r + 1)).choose (k - (r + 1)) := by
      apply sum_le_sum
      intro R hR
      rw [mem_powersetCard] at hR
      calc _ ≤ _ := card_biUnion_le
      _ = ∑ x ∈ C R \ R, (n - (r + 1)).choose (k - (r + 1)) := by
          apply sum_congr rfl
          intro x hx
          have hxR : x ∉ R := (mem_sdiff.1 hx).2
          have hc : #(insert x R) = r + 1 := by rw [card_insert_of_notMem hxR, hR.2]
          rw [card_star _ (by omega), hc]
      _ = #(C R \ R) * (n - (r + 1)).choose (k - (r + 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ k * (n - (r + 1)).choose (k - (r + 1)) := by
          gcongr
          have h1 := (hC R hR.2).1
          have h2 : #(C R) = k := (mem_powersetCard.1 (hF h1)).2
          calc #(C R \ R) ≤ #(C R) := card_le_card sdiff_subset
          _ = k := h2
  _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, hAk]

lemma growth {n k r : ℕ} (hrk : r < k) (hn : r + k.choose r * k * k < n) :
    k.choose r * (k * (n - (r + 1)).choose (k - (r + 1))) < (n - r).choose (k - r) := by
  have h1 : 1 ≤ k.choose r := Nat.choose_pos hrk.le
  have hkk : k ≤ k.choose r * k * k := by
    have hk1 : 1 ≤ k := by omega
    calc k = 1 * k * 1 := by ring
    _ ≤ k.choose r * k * k := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) hk1
  set N := n - (r + 1) with hNdef
  set j := k - (r + 1) with hjdef
  have hN : n - r = N + 1 := by omega
  have hj : k - r = j + 1 := by omega
  rw [hN, hj]
  have hid := Nat.add_one_mul_choose_eq N j
  have hc : 0 < N.choose j := Nat.choose_pos (by omega)
  have hK : k.choose r * k * (j + 1) < N + 1 := by
    have : k.choose r * k * (j + 1) ≤ k.choose r * k * k := Nat.mul_le_mul_left _ (by omega)
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := j + 1)
  calc k.choose r * (k * N.choose j) * (j + 1) = (k.choose r * k * (j + 1)) * N.choose j := by ring
  _ < (N + 1) * N.choose j := Nat.mul_lt_mul_of_pos_right hK hc
  _ = (N + 1).choose (j + 1) * (j + 1) := hid

theorem main (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B)) →
      #𝓕 ≤ (n - r).choose (k - r) ∧
      (#𝓕 = (n - r).choose (k - r) ↔
        ∃ R : Finset (Fin n), #R = r ∧
          𝓕 = ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) := by
  refine ⟨r + k.choose r * k * k, fun n hn 𝓕 hF hI => ?_⟩
  have hkn : k ≤ n := by
    have h1 := Nat.choose_pos hrk
    have hk1 : 1 ≤ k := by omega
    have : 1 * k * 1 ≤ k.choose r * k * k := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) hk1
    omega
  have hpos : 0 < (n - r).choose (k - r) := Nat.choose_pos (by omega)
  have hrev : (∃ R : Finset (Fin n), #R = r ∧
      𝓕 = ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) →
      #𝓕 = (n - r).choose (k - r) := by
    rintro ⟨R, hR, rfl⟩
    rw [card_star R (by omega), hR]
  by_cases hcom : ∃ R : Finset (Fin n), #R = r ∧ ∀ B ∈ 𝓕, R ⊆ B
  · obtain ⟨R, hR, hRB⟩ := hcom
    have hsub : 𝓕 ⊆ ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A) :=
      fun B hB => mem_filter.2 ⟨hF hB, hRB B hB⟩
    have hcard := card_star R (by omega : #R ≤ k)
    rw [hR] at hcard
    refine ⟨hcard ▸ card_le_card hsub,
      fun h => ⟨R, hR, eq_of_subset_of_card_le hsub (by omega)⟩, hrev⟩
  · have hlt : #𝓕 < (n - r).choose (k - r) := by
      rcases 𝓕.eq_empty_or_nonempty with h | ⟨A, hA⟩
      · simp [h, hpos]
      · push Not at hcom
        rcases hrk.lt_or_eq with hrk' | hrk'
        · have hex : ∀ R : Finset (Fin n), ∃ C, #R = r → C ∈ 𝓕 ∧ ¬ R ⊆ C := by
            intro R
            by_cases hR : #R = r
            · obtain ⟨C, hC, hRC⟩ := hcom R hR
              exact ⟨C, fun _ => ⟨hC, hRC⟩⟩
            · exact ⟨∅, fun h => absurd h hR⟩
          choose C hC using hex
          exact (key_card hrk' 𝓕 hF hI A hA C hC).trans_lt (growth hrk' hn)
        · exfalso
          have hAk : #A = k := (mem_powersetCard.1 (hF hA)).2
          obtain ⟨B, hB, hAB⟩ := hcom A (by omega)
          have h1 := hI A hA B hB
          have : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hAB (this ▸ inter_subset_right)
    exact ⟨hlt.le, fun h => absurd h hlt.ne, hrev⟩

end EKRrAux

open Finset in
theorem solution (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B)) →
      #𝓕 ≤ (n - r).choose (k - r) ∧
      (#𝓕 = (n - r).choose (k - r) ↔
        ∃ R : Finset (Fin n), #R = r ∧
          𝓕 = ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) :=
  EKRrAux.main k r hr hrk
