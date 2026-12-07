-- Prove2me | solution 1 for BirthdayEntropy.Soundness.Supplement.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:03:18.281607+00:00
-- url     : https://prove2.me/submissions/c62ce2ee-ab02-4b80-8491-d3a8ed5a6f52

import Mathlib
import Definitions.hex_ea.hex_12.Def_BirthdayEntropy_Soundness_Supplement_Agreement

set_option autoImplicit false
open scoped Classical

namespace BEA1
open BirthdayEntropy.Soundness BirthdayEntropy.Soundness.Supplement

lemma mem_signed_iff {n ℓ : ℕ} (w : Vertex n ℓ) (i : Fin n) (b : Bool) :
    (i, b) ∈ signed w ↔ ∃ h : i ∈ w.1.val, w.2 ⟨i, h⟩ = b := by
  unfold signed
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    subst hj1
    exact ⟨j.2, by simpa using hj2⟩
  · rintro ⟨h, hb⟩
    exact ⟨⟨i, h⟩, rfl, hb⟩

lemma inc_le {n ℓ : ℕ} (H : Finset (Vertex n ℓ)) (i : Fin n) (b : Bool) :
    (H.filter (fun v => i ∈ v.1.val)).card ≤ bitCount H i b + bitCount H i (!b) := by
  unfold bitCount
  calc (H.filter (fun v => i ∈ v.1.val)).card
      ≤ (H.filter (fun v => (i,b) ∈ signed v) ∪ H.filter (fun v => (i,!b) ∈ signed v)).card := by
        apply Finset.card_le_card
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_signed_iff, mem_signed_iff]
        cases hc : w.2 ⟨i, hw.2⟩
        · cases b
          · exact Or.inl ⟨hw.1, hw.2, hc⟩
          · exact Or.inr ⟨hw.1, hw.2, by simpa using hc⟩
        · cases b
          · exact Or.inr ⟨hw.1, hw.2, by simpa using hc⟩
          · exact Or.inl ⟨hw.1, hw.2, hc⟩
    _ ≤ _ := Finset.card_union_le _ _

theorem main (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (H : Finset (Vertex n ℓ)) (hH : H.card = Nat.choose n ℓ)
    (g : Fin n → Bool) (hg : IsMajority H g) :
    heavyError H g ≤ 16 * qcon H / ratio n ℓ := by
  have hHpos : (0 : ℝ) < H.card := by
    rw [hH]; exact_mod_cast Nat.choose_pos hℓn
  have hr : 0 < ratio n ℓ := by
    unfold ratio; apply div_pos <;> exact_mod_cast (by omega)
  set E := H.filter (heavyErrorEvent H g) with hE
  -- each error vertex disagrees with many w
  have key : ∀ v ∈ E, ratio n ℓ / 16 * (H.card : ℝ) ≤ ((H.filter (fun w => disagrees v w)).card : ℝ) := by
    intro v hv
    rw [hE, Finset.mem_filter] at hv
    obtain ⟨i, hi, hvi⟩ := hv.2
    have hheavy : ratio n ℓ / 8 ≤ incidence H i := (Finset.mem_filter.mp hi).2
    unfold incidence at hheavy
    rw [le_div_iff₀ hHpos] at hheavy
    have h1 := inc_le H i (g i)
    have h2 := hg i hi
    have h3 : (bitCount H i (g i) : ℝ) ≤ (H.filter (fun w => disagrees v w)).card := by
      unfold bitCount
      exact_mod_cast Finset.card_le_card (by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, i, ?_⟩
        cases hgi : g i
        · rw [hgi] at hvi hw; exact Or.inr ⟨hvi, hw.2⟩
        · rw [hgi] at hvi hw; exact Or.inl ⟨hvi, hw.2⟩)
    have h1' : ((H.filter (fun v => i ∈ v.1.val)).card : ℝ) ≤ bitCount H i (g i) + bitCount H i (!g i) := by
      exact_mod_cast h1
    have h2' : (bitCount H i (!g i) : ℝ) ≤ bitCount H i (g i) := by exact_mod_cast h2
    nlinarith
  have hpairs : ((H ×ˢ H).filter (fun vw => disagrees vw.1 vw.2)).card
      = ∑ v ∈ H, (H.filter (fun w => disagrees v w)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.card_filter]
  have hlow : (E.card : ℝ) * (ratio n ℓ / 16 * (H.card : ℝ))
      ≤ (((H ×ˢ H).filter (fun vw => disagrees vw.1 vw.2)).card : ℝ) := by
    rw [hpairs]; push_cast
    calc (E.card : ℝ) * (ratio n ℓ / 16 * (H.card : ℝ))
        = ∑ v ∈ E, ratio n ℓ / 16 * (H.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ E, ((H.filter (fun w => disagrees v w)).card : ℝ) := Finset.sum_le_sum key
      _ ≤ ∑ v ∈ H, ((H.filter (fun w => disagrees v w)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  unfold heavyError qcon
  rw [← hE, le_div_iff₀ hr, div_mul_eq_mul_div, div_le_iff₀ hHpos]
  set P : ℝ := (((H ×ˢ H).filter (fun vw => disagrees vw.1 vw.2)).card : ℝ)
  have : 16 * (P / (H.card : ℝ) ^ 2) * H.card = 16 * P / H.card := by
    field_simp
  rw [this, le_div_iff₀ hHpos]
  nlinarith [hlow]

end BEA1

open BirthdayEntropy.Soundness BirthdayEntropy.Soundness.Supplement in
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (H : Finset (Vertex n ℓ)) (hH : H.card = Nat.choose n ℓ)
    (g : Fin n → Bool) (hg : IsMajority H g) :
    heavyError H g ≤ 16 * qcon H / ratio n ℓ :=
  BEA1.main n ℓ hn hℓ hℓn H hH g hg
