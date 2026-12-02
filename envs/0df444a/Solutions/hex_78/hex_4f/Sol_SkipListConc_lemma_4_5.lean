-- Prove2me | solution 1 for SkipListConc.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:57:55.697153+00:00
-- url     : https://prove2.me/submissions/b483d466-b24a-4efd-aac3-dd6edcc44cc9

import Mathlib
import Definitions.hex_9e.hex_3a.Def_SkipListConc_hitTime
import Definitions.hex_86.hex_a4.Def_SkipListConc_dMor

section
namespace SkipListConc.Dev.L45

open SkipListConc

lemma morris_succ_ge {p : ℝ} {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (j : ℕ) (hj : 1 ≤ j) :
    morris p ξ x j ω ≤ morris p ξ x (j + 1) ω := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  show morris p ξ x (k + 1) ω ≤ morris p ξ x (k + 2) ω
  simp only [morris]
  split_ifs <;> omega

lemma morris_mono {p : ℝ} {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    morris p ξ x a ω ≤ morris p ξ x b ω := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact ih.trans (morris_succ_ge ξ x ω b (by omega))

lemma morris_one {p : ℝ} {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) : morris p ξ x 1 ω = 1 := by simp [morris]

lemma morris_pos {p : ℝ} {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (j : ℕ) : 1 ≤ morris p ξ x j ω := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [morris]
  · exact (morris_one ξ x ω).symm.le.trans (morris_mono ξ x ω 1 j le_rfl hj)

lemma count_le (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (f ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (((Finset.range f).filter fun j => morris p ξ x j ω ≤ ℓ).card : ℕ∞) ≤
      min (f : ℕ∞) (hitTime p ξ x (ℓ + 1) ω) := by
  refine le_min ?_ ?_
  · exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  · unfold hitTime
    split_ifs with h
    · have hs := Nat.find_spec h
      have hpos := hs.1
      rw [Nat.cast_le]
      calc _ ≤ (Finset.range (Nat.find h)).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            rcases Nat.eq_zero_or_pos j with rfl | hj0
            · omega
            · by_contra hlt
              have := morris_mono (p := p) ξ x ω (Nat.find h) j hpos (by omega)
              omega
        _ = _ := Finset.card_range _
    · exact le_top

lemma sum_eq (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (f L : ℕ) :
    ∑ j ∈ Finset.range f, (L + 1 - morris p ξ x j ω) =
      ∑ ℓ ∈ Finset.Icc 1 L, ((Finset.range f).filter fun j => morris p ξ x j ω ≤ ℓ).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := morris_pos (p := p) ξ x ω j
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 L).filter (fun ℓ => morris p ξ x j ω ≤ ℓ) =
      Finset.Icc (morris p ξ x j ω) L := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this, Nat.card_Icc]

lemma min_le_two (f : ℕ) (hf : 1 ≤ f) (S : ℕ∞) (hS : 1 ≤ S) :
    min (f : ℕ∞) (1 + S) ≤ 2 * min (f : ℕ∞) S := by
  induction S using ENat.recTopCoe with
  | top =>
    rw [add_top, min_eq_left le_top]
    calc (f : ℕ∞) ≤ 1 * f := by simp
      _ ≤ 2 * f := by gcongr; norm_num
      _ = 2 * min (f : ℕ∞) ⊤ := by rw [min_eq_left le_top]
  | coe s =>
    have hs : 1 ≤ s := by exact_mod_cast hS
    rw [show (1 : ℕ∞) + (s : ℕ∞) = ((1 + s : ℕ) : ℕ∞) by norm_cast]
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_cast]
    have hm : Monotone (Nat.cast : ℕ → ℕ∞) := Nat.mono_cast
    rw [← hm.map_min, ← hm.map_min, ← Nat.cast_mul, Nat.cast_le]
    omega

end SkipListConc.Dev.L45

namespace SkipListConc

open SkipListConc.Dev.L45 in
theorem chk_lemma_4_5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (G : ℕ → Ω → ℕ∞)
    (hG : ∀ ω : Ω, ∀ ℓ : ℕ, 2 ≤ ℓ →
      hitTime p ξ x ℓ ω = 1 + ∑ r ∈ Finset.Icc 1 (ℓ - 1), G r ω) :
    ∀ f L : ℕ, 1 ≤ f → 1 ≤ L → ∀ ω : Ω,
      ((dMor p ξ x f L ω : ℕ) : ℕ∞) ≤
        2 * ∑ ℓ ∈ Finset.Icc 1 L, min (f : ℕ∞) (∑ r ∈ Finset.Icc 1 ℓ, G r ω) := by
  intro f L hf hL ω
  unfold dMor
  rw [sum_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
  have h1 := count_le p ξ x ω f ℓ hℓ1
  have h2 := hG ω (ℓ + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h2
  rw [h2] at h1
  refine h1.trans ((min_le_two f hf _ ?_).trans le_rfl)
  -- S ≥ 1
  by_contra hlt
  have h0 : (∑ r ∈ Finset.Icc 1 ℓ, G r ω) = 0 := by
    simpa using hlt
  have := hG ω (ℓ + 1) (by omega)
  simp only [Nat.add_sub_cancel, h0, add_zero] at this
  unfold hitTime at this
  split_ifs at this with h
  · have hs : 1 ≤ Nat.find h ∧ ℓ + 1 ≤ morris p ξ x (Nat.find h) ω := by
      have := Nat.find_spec h
      simpa using this
    have := Nat.cast_injective (R := ℕ∞) this
    have h3 : Nat.find h = 1 := by exact_mod_cast this
    have := hs.2
    rw [h3, morris_one] at this
    omega
  · simp at this
end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_5 := @SkipListConc.chk_lemma_4_5
