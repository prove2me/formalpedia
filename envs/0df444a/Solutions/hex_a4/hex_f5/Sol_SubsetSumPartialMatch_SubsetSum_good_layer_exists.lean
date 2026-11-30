-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.good_layer_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:26.753589+00:00
-- url     : https://prove2.me/submissions/e39ae293-f80f-49f5-a799-780e73e95ecf

import Mathlib
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction

namespace SubsetSumPartialMatch.SubsetSum
open Finset

/-- The prefix coordinates. -/
def preSet (n : ℕ) : Finset (Fin n) := univ.filter fun i : Fin n => i.val < n / 3

/-- Hamming layer sums: prefix subsets `T` with `|T ∆ C| = w`. -/
def layerSums {n : ℕ} (z : Fin n → ℤ) (C : Finset (Fin n)) (w : ℕ) : Finset ℤ :=
  ((preSet n).powerset.filter fun T => (symmDiff T C).card = w).image fun T => ∑ i ∈ T, z i

lemma layerSums_card_le {n : ℕ} (z : Fin n → ℤ) (c : Fin n → Bool) (ℓ w : ℕ) :
    (layerSums z ((preSet n).filter fun i => c i = true) w).card
      ≤ (correctKeys z c ℓ w).card := by
  classical
  let K : ℤ := ∑ i, if n / 3 ≤ i.val ∧ i.val < n / 3 + ℓ ∧ c i = true then z i else 0
  have key : (layerSums z ((preSet n).filter fun i => c i = true) w).image (· + K)
      ⊆ correctKeys z c ℓ w := by
    intro k hk
    simp only [layerSums, mem_image, mem_filter, mem_powerset] at hk
    obtain ⟨_, ⟨T, ⟨hTP, hTw⟩, rfl⟩, rfl⟩ := hk
    have hTpre : ∀ i ∈ T, i.val < n / 3 := fun i hi => by
      have := hTP hi; simpa [preSet] using this
    let a : Fin n → ℤ := fun i => if i.val < n / 3 then (if i ∈ T then 1 else 0)
      else if i.val < n / 3 + ℓ then (if c i then 1 else 0) else 0
    unfold correctKeys
    rw [mem_image]
    refine ⟨a, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨?_, ?_⟩
      · unfold leftList
        rw [Fintype.mem_piFinset]
        intro i
        simp only [a]
        by_cases h1 : i.val < n / 3
        · have : i.val < n / 3 + ℓ := by omega
          rw [if_pos h1, if_pos this]; split_ifs <;> simp
        · rw [if_neg h1]
          by_cases h2 : i.val < n / 3 + ℓ
          · rw [if_pos h2, if_pos h2]; split_ifs <;> simp
          · rw [if_neg h2, if_neg h2]; simp
      · unfold rightList
        rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, ?_⟩
        · simp only [a, Pi.sub_apply, boolVec]
          by_cases h1 : i.val < n / 3
          · rw [if_pos h1, if_pos h1]
            by_cases hc : c i <;> by_cases hiT : i ∈ T <;> simp [hc, hiT]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : i.val < n / 3 + ℓ
            · rw [if_pos h2, if_pos h2]; simp
            · rw [if_neg h2, if_neg h2]; by_cases hc : c i <;> simp [hc]
        · rw [← hTw]
          congr 1
          ext i
          rw [mem_filter, Finset.mem_symmDiff, mem_filter]
          simp only [mem_univ, true_and, Pi.sub_apply, boolVec, a, preSet, mem_filter]
          by_cases h1 : i.val < n / 3
          · rw [if_pos h1]
            by_cases hc : c i <;> by_cases hiT : i ∈ T <;> simp [hc, hiT, h1]
          · have hiT : i ∉ T := fun h => h1 (hTpre i h)
            simp [h1, hiT]
    · unfold leftKey dot
      have hT : ∑ i ∈ T, z i = ∑ i, if i ∈ T then z i else 0 := by
        rw [← sum_filter]; congr 1; ext; simp
      rw [hT, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [a]
      by_cases h1 : i.val < n / 3
      · have : ¬ (n / 3 ≤ i.val ∧ i.val < n / 3 + ℓ ∧ c i = true) := fun h => by omega
        rw [if_pos h1, if_neg this]; split_ifs <;> simp
      · have hiT : i ∉ T := fun h => h1 (hTpre i h)
        rw [if_neg h1, if_neg hiT]
        by_cases h2 : i.val < n / 3 + ℓ
        · rw [if_pos h2]; by_cases hc : c i <;> simp [hc, h2] <;> omega
        · rw [if_neg h2]; simp [h2]
  have := card_le_card key
  rwa [card_image_of_injective _ (add_left_injective K)] at this


lemma preSet_card (n : ℕ) : (preSet n).card = n / 3 := by
  unfold preSet
  have := Fin.card_filter_val_lt (n := n) (m := n / 3)
  rw [this]; omega

lemma prefixSums_le_two_low {n : ℕ} (z : Fin n → ℤ) (C : Finset (Fin n)) (hC : C ⊆ preSet n) :
    (prefixSums z).card ≤
      2 * (((preSet n).powerset.filter fun T => 2 * (symmDiff T C).card ≤ n / 3).image
        fun T => ∑ i ∈ T, z i).card := by
  classical
  set Slow := ((preSet n).powerset.filter fun T => 2 * (symmDiff T C).card ≤ n / 3).image
        fun T => ∑ i ∈ T, z i with hSlow
  set tot := ∑ i ∈ preSet n, z i
  have hsub : prefixSums z ⊆ Slow ∪ Slow.image (fun x => tot - x) := by
    intro σ hσ
    unfold prefixSums at hσ
    rw [mem_image] at hσ
    obtain ⟨T, hT, rfl⟩ := hσ
    have hTP : T ⊆ preSet n := by simpa [preSet] using hT
    by_cases hd : 2 * (symmDiff T C).card ≤ n / 3
    · exact mem_union_left _ (mem_image.2 ⟨T, mem_filter.2 ⟨mem_powerset.2 hTP, hd⟩, rfl⟩)
    · refine mem_union_right _ (mem_image.2 ⟨∑ i ∈ preSet n \ T, z i, ?_, ?_⟩)
      · refine mem_image.2 ⟨preSet n \ T, mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩, rfl⟩
        have heq : symmDiff (preSet n \ T) C = preSet n \ symmDiff T C := by
          ext i
          simp only [Finset.mem_symmDiff, mem_sdiff]
          by_cases hi : i ∈ preSet n
          · by_cases hiT : i ∈ T <;> by_cases hiC : i ∈ C <;> simp [hi, hiT, hiC]
          · have h1 : i ∉ T := fun h => hi (hTP h)
            have h2 : i ∉ C := fun h => hi (hC h)
            simp [hi, h1, h2]
        have hsd : symmDiff T C ⊆ preSet n := by
          intro i hi
          rw [Finset.mem_symmDiff] at hi
          rcases hi with ⟨h, _⟩ | ⟨h, _⟩
          · exact hTP h
          · exact hC h
        rw [heq, card_sdiff_of_subset hsd, preSet_card]
        have := card_le_card hsd
        rw [preSet_card] at this
        omega
      · simp only [tot]
        rw [← sum_sdiff hTP]; ring
  calc (prefixSums z).card ≤ (Slow ∪ Slow.image (fun x => tot - x)).card := card_le_card hsub
    _ ≤ Slow.card + (Slow.image (fun x => tot - x)).card := card_union_le _ _
    _ ≤ Slow.card + Slow.card := by have := card_image_le (s := Slow) (f := fun x => tot - x); omega
    _ = 2 * Slow.card := by ring

lemma low_subset_layers {n : ℕ} (hn : 6 ∣ n) (z : Fin n → ℤ) (C : Finset (Fin n)) :
    (((preSet n).powerset.filter fun T => 2 * (symmDiff T C).card ≤ n / 3).image
        fun T => ∑ i ∈ T, z i) ⊆ (range (n / 6 + 1)).biUnion (layerSums z C) := by
  intro σ hσ
  rw [mem_image] at hσ
  obtain ⟨T, hT, rfl⟩ := hσ
  rw [mem_filter] at hT
  rw [mem_biUnion]
  refine ⟨(symmDiff T C).card, ?_, ?_⟩
  · rw [mem_range]; obtain ⟨k, rfl⟩ := hn; omega
  · exact mem_image.2 ⟨T, mem_filter.2 ⟨hT.1, rfl⟩, rfl⟩

end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum Finset in
theorem solution {l r ξ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n)
    (z : Fin n → ℤ) (τ : ℤ) (c : Fin n → Bool) (hc : IsSolution z τ c) :
    ∃ w ≤ n / 6, (Nsum z : ℝ) / ((n : ℝ) / 3 + 2) ≤
      ((correctKeys z c (splitPoint n l r (density n w)) w).card : ℝ) := by
  classical
  set C := (preSet n).filter fun i => c i = true
  have hC : C ⊆ preSet n := filter_subset _ _
  obtain ⟨w, hw, hmax⟩ := exists_max_image (range (n / 6 + 1))
    (fun w => (layerSums z C w).card) ⟨0, by simp⟩
  have h1 := prefixSums_le_two_low z C hC
  have h2 := card_le_card (low_subset_layers hn z C)
  have h3 := card_biUnion_le (s := range (n / 6 + 1)) (t := layerSums z C)
  have h4 : ∑ u ∈ range (n / 6 + 1), (layerSums z C u).card ≤
      (range (n / 6 + 1)).card * (layerSums z C w).card := by
    have := sum_le_card_nsmul (range (n / 6 + 1)) (fun u => (layerSums z C u).card)
      ((layerSums z C w).card) hmax
    simpa using this
  rw [card_range] at h4
  have hN : Nsum z ≤ 2 * ((n / 6 + 1) * (layerSums z C w).card) := by
    unfold Nsum; omega
  refine ⟨w, by rw [mem_range] at hw; omega, ?_⟩
  have h5 := layerSums_card_le z c (splitPoint n l r (density n w)) w
  have hden : (n : ℝ) / 3 + 2 = 2 * (((n / 6 : ℕ) : ℝ) + 1) := by
    obtain ⟨k, rfl⟩ := hn
    rw [show 6 * k / 6 = k by omega]; push_cast; ring
  rw [hden, div_le_iff₀ (by positivity)]
  have : (Nsum z : ℝ) ≤ 2 * (((n / 6 : ℕ) : ℝ) + 1) * (layerSums z C w).card := by
    exact_mod_cast (by nlinarith : Nsum z ≤ 2 * (n / 6 + 1) * (layerSums z C w).card)
  calc (Nsum z : ℝ) ≤ 2 * (((n / 6 : ℕ) : ℝ) + 1) * (layerSums z C w).card := this
    _ ≤ _ := by rw [mul_comm]; gcongr
