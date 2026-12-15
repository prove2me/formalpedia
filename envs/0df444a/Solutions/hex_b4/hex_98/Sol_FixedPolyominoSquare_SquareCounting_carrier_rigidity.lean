-- Prove2me | solution 1 for FixedPolyominoSquare.SquareCounting.carrier_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:36:03.214889+00:00
-- url     : https://prove2.me/submissions/d61f3a3a-4add-46c5-b510-bb798f97cdbf

import Definitions.hex_aa.hex_fb.Def_FixedPolyominoSquare_SquareCounting_Carriers

open FixedPolyominoSquare.SquareCounting

namespace CRHelp
open Classical

lemma mem_square_iff (n : ℕ) (p : Cell) :
    p ∈ square n ↔ 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n := by
  obtain ⟨x, y⟩ := p
  show (x, y) ∈ ((Finset.range n ×ˢ Finset.range n).image
    (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
    simp only
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨x.toNat, y.toNat⟩, ⟨by omega, by omega⟩, by simp; omega, by simp; omega⟩

lemma addr_le (R : ℕ) (a b : Bool) (c l h : ℕ) (hc : c < h) (hl : l < sAmp R) :
    8 ≤ address R a b c l ∧ address R a b c l ≤ 4 * sAmp R * h + 7 := by
  have h1 : sAmp R * c + l < sAmp R * h := by
    calc sAmp R * c + l < sAmp R * c + sAmp R := by omega
      _ = sAmp R * (c + 1) := by ring
      _ ≤ sAmp R * h := Nat.mul_le_mul_left _ hc
  have h2 : 4 * sAmp R * h = 4 * (sAmp R * h) := by ring
  unfold address
  constructor
  · omega
  · split_ifs <;> omega

lemma key (W : WangSystem) (R : ℕ) (d : CarrierData W R) (q : Cell)
    (hq : q ∈ square (Ps W R)) :
    q ∈ carrier W R d ∨
      (q = (((16 + 4 * (wangType d).val : ℕ) : ℤ), 17) ∨ q = (((17 + 4 * (wangType d).val : ℕ) : ℤ), 16) ∨
       q = (((17 + 4 * (wangType d).val : ℕ) : ℤ), 17) ∨ q = dent W R d 0 ∨ q = dent W R d 1 ∨
       q = dent W R d 2 ∨ q = dent W R d 3) := by
  by_cases hc : q ∈ cavity d
  · right
    rw [cavity, FixedPolyominoSquare.SquareCounting.translate, Finset.mem_image] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    simp only [plug, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (by simp only [cavityOrigin, Prod.ext_iff]; push_cast; constructor <;> simp <;> ring)
    · exact Or.inr (Or.inl (by simp only [cavityOrigin, Prod.ext_iff]; push_cast; constructor <;> simp <;> ring))
    · exact Or.inr (Or.inr (Or.inl (by simp only [cavityOrigin, Prod.ext_iff]; push_cast; constructor <;> simp <;> ring)))
  by_cases hd : ∃ D, q = dent W R d D
  · right; right; right
    obtain ⟨D, rfl⟩ := hd
    fin_cases D <;> simp
  · left
    push Not at hd
    unfold carrier
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    left
    refine ⟨hq, ?_⟩
    rintro (h | ⟨D, _, hD⟩)
    · exact hc h
    · exact hd D hD.symm


lemma dent_facts (W : WangSystem) (R : ℕ) (d : CarrierData W R) :
    (∃ a : ℤ, dent W R d 0 = (0, a) ∧ 8 ≤ a ∧ a ≤ (Ks W R : ℤ) + 7) ∧
    dent W R d 1 = ((Ps W R : ℤ) - 1, (Ps W R : ℤ) - 8) ∧
    (∃ a : ℤ, dent W R d 2 = (a, 0) ∧ 8 ≤ a ∧ a ≤ (Ks W R : ℤ) + 7) ∧
    dent W R d 3 = ((Ps W R : ℤ) - 8, (Ps W R : ℤ) - 1) := by
  have hb : ((bStar W R : ℕ) : ℤ) = (Ps W R : ℤ) - 8 := by
    unfold bStar Ps; push_cast [show 8 ≤ Ks W R + 4 * W.types + 64 by omega]; ring
  have hKh : 4 * sAmp R * W.horizontal ≤ Ks W R := by
    unfold Ks; exact Nat.mul_le_mul_left _ (le_max_left _ _)
  have hKv : 4 * sAmp R * W.vertical ≤ Ks W R := by
    unfold Ks; exact Nat.mul_le_mul_left _ (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨_, rfl, ?_⟩
    have := addr_le R (opening d 2) (opening d 3) (W.west (wangType d)).val (ampLabel d 0).val
      W.horizontal (W.west (wangType d)).isLt (ampLabel d 0).isLt
    constructor <;> push_cast <;> omega
  · simp only [dent]; simp [hb]
  · refine ⟨_, rfl, ?_⟩
    have := addr_le R (opening d 0) (opening d 1) (W.south (wangType d)).val (ampLabel d 2).val
      W.vertical (W.south (wangType d)).isLt (ampLabel d 2).isLt
    constructor <;> push_cast <;> omega
  · simp only [dent]; simp [hb]

end CRHelp

open CRHelp in
theorem solution (W : WangSystem) (R : ℕ) (hR : 2 ≤ R) (d : CarrierData W R) :
    ((∀ p : Cell, p ∈ square (Ps W R) → p + (1, 0) ∈ square (Ps W R) →
        p + (2, 0) ∈ square (Ps W R) →
        p ∈ carrier W R d ∨ p + (1, 0) ∈ carrier W R d ∨ p + (2, 0) ∈ carrier W R d) ∧
      (∀ p : Cell, p ∈ square (Ps W R) → p + (0, 1) ∈ square (Ps W R) →
        p + (0, 2) ∈ square (Ps W R) →
        p ∈ carrier W R d ∨ p + (0, 1) ∈ carrier W R d ∨ p + (0, 2) ∈ carrier W R d)) ∧
    (∀ p ∈ square (Ps W R),
      (p.1 = 1 ∨ p.1 = 2 ∨ p.2 = 1 ∨ p.2 = 2 ∨
        ((p.1 < 3 ∨ (Ps W R : ℤ) - 3 ≤ p.1) ∧
          (p.2 < 3 ∨ (Ps W R : ℤ) - 3 ≤ p.2))) → p ∈ carrier W R d) := by
  obtain ⟨⟨a0, h0, h0l, h0u⟩, h1, ⟨a2, h2, h2l, h2u⟩, h3⟩ := dent_facts W R d
  have hu := (wangType d).isLt
  have hP : (Ps W R : ℤ) = (Ks W R : ℤ) + 4 * (W.types : ℤ) + 64 := by
    unfold Ps; push_cast; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp hp1 hp2
    have k1 := key W R d _ hp
    have k2 := key W R d _ hp1
    have k3 := key W R d _ hp2
    rcases k1 with k1 | k1
    · exact Or.inl k1
    rcases k2 with k2 | k2
    · exact Or.inr (Or.inl k2)
    rcases k3 with k3 | k3
    · exact Or.inr (Or.inr k3)
    exfalso
    rw [mem_square_iff] at hp hp1 hp2
    rw [h0, h1, h2, h3] at k1 k2 k3
    obtain ⟨x, y⟩ := p
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at k1 k2 k3 hp hp1 hp2
    push_cast at k1 k2 k3
    omega
  · intro p hp hp1 hp2
    have k1 := key W R d _ hp
    have k2 := key W R d _ hp1
    have k3 := key W R d _ hp2
    rcases k1 with k1 | k1
    · exact Or.inl k1
    rcases k2 with k2 | k2
    · exact Or.inr (Or.inl k2)
    rcases k3 with k3 | k3
    · exact Or.inr (Or.inr k3)
    exfalso
    rw [mem_square_iff] at hp hp1 hp2
    rw [h0, h1, h2, h3] at k1 k2 k3
    obtain ⟨x, y⟩ := p
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at k1 k2 k3 hp hp1 hp2
    push_cast at k1 k2 k3
    omega
  · intro p hp hc
    rcases key W R d _ hp with k | k
    · exact k
    exfalso
    rw [mem_square_iff] at hp
    rw [h0, h1, h2, h3] at k
    obtain ⟨x, y⟩ := p
    simp only [Prod.ext_iff] at k hp hc
    push_cast at k
    omega
