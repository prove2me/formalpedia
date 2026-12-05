-- Prove2me | solution 1 for MindUpload.OpenRI.tiedPermutationRejectionCount_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T09:04:16.831607+00:00
-- url     : https://prove2.me/submissions/c5a1d064-7850-43e3-a849-0ad45cef9013

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Group.Int
namespace MindUpload.OpenRI

theorem tiedPermutationRejectionCount_exact
    {n : ℕ} (score : Fin n → ℤ) (hs : Antitone score)
    (a k b : Fin n) (hab : a ≤ k ∧ k ≤ b)
    (hblock : ∀ j, score j = score k ↔ a ≤ j ∧ j ≤ b) :
    let rejected := Finset.univ.filter (fun i : Fin n =>
      (Finset.univ.filter (fun j : Fin n => score i ≤ score j)).card ≤ k.val + 1)
    rejected.card = if b = k then k.val + 1 else a.val := by
  intro rejected
  have hab' : a ≤ b := le_trans hab.1 hab.2
  have hblk : ∀ i, a ≤ i → i ≤ b → score i = score k := fun i h1 h2 => (hblock i).2 ⟨h1, h2⟩
  have hsa : score a = score k := hblk a le_rfl hab'
  have hsb : score b = score k := hblk b hab' le_rfl
  have hlt : ∀ i, i < a → score k < score i := by
    intro i hi
    have h1 : score a ≤ score i := hs hi.le
    rw [hsa] at h1
    refine lt_of_le_of_ne h1 (fun h => ?_)
    have := ((hblock i).1 h.symm).1
    exact absurd hi (not_lt.2 this)
  have hgt : ∀ i, b < i → score i < score k := by
    intro i hi
    have h1 : score i ≤ score b := hs hi.le
    rw [hsb] at h1
    refine lt_of_le_of_ne h1 (fun h => ?_)
    have := ((hblock i).1 h).2
    exact absurd hi (not_lt.2 this)
  have hmem : ∀ i, i ∈ rejected ↔ (i < a ∨ (b = k ∧ i ≤ b)) := by
    intro i
    simp only [rejected, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge i a with hia | hia
    · have hsub : Finset.univ.filter (fun j : Fin n => score i ≤ score j) ⊆ Finset.Iio a := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Iio]
        by_contra hja
        have hja' : a ≤ j := not_lt.1 hja
        have hik := hlt i hia
        rcases le_or_gt j b with hjb | hjb
        · rw [hblk j hja' hjb] at hj; exact absurd hj (not_le.2 hik)
        · have := hgt j hjb; exact absurd (lt_of_lt_of_le this (le_of_lt hik)) (not_lt.2 hj)
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hc
      have hak : a.val ≤ k.val := hab.1
      constructor
      · intro _; exact Or.inl hia
      · intro _; omega
    · rcases le_or_gt i b with hib | hib
      · have hsi : score i = score k := hblk i hia hib
        have heq : Finset.univ.filter (fun j : Fin n => score i ≤ score j) = Finset.Iic b := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, hsi]
          constructor
          · intro hj
            by_contra hjb
            exact absurd hj (not_le.2 (hgt j (not_le.1 hjb)))
          · intro hjb
            rcases lt_or_ge j a with hja | hja
            · exact (hlt j hja).le
            · exact (hblk j hja hjb).ge
        rw [heq, Fin.card_Iic]
        have hkb : k.val ≤ b.val := hab.2
        have hia' : ¬ i < a := not_lt.2 hia
        constructor
        · intro h; right; exact ⟨Fin.ext (by omega), hib⟩
        · rintro (h | ⟨h, _⟩)
          · exact absurd h hia'
          · rw [h]
      · have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => score i ≤ score j) := by
          intro j hj
          simp only [Finset.mem_Iic] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs hj
        have hc := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hc
        have hkb : k.val ≤ b.val := hab.2
        have hib' : b.val < i.val := hib
        have hia' : ¬ i < a := not_lt.2 hia
        constructor
        · intro h; omega
        · rintro (h | ⟨_, h⟩)
          · exact absurd h hia'
          · exact absurd hib (not_lt.2 h)
  split_ifs with hbk
  · have : rejected = Finset.Iic k := by
      ext i
      rw [hmem, Finset.mem_Iic]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact le_trans h.le hab.1
        · rw [← hbk]; exact h
      · intro h; right; exact ⟨hbk, hbk ▸ h⟩
    rw [this, Fin.card_Iic]
  · have : rejected = Finset.Iio a := by
      ext i
      rw [hmem, Finset.mem_Iio]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h hbk
      · intro h; exact Or.inl h
    rw [this, Fin.card_Iio]
end MindUpload.OpenRI

open MindUpload.OpenRI in
theorem solution
    {n : ℕ} (score : Fin n → ℤ) (hs : Antitone score)
    (a k b : Fin n) (hab : a ≤ k ∧ k ≤ b)
    (hblock : ∀ j, score j = score k ↔ a ≤ j ∧ j ≤ b) :
    let rejected := Finset.univ.filter (fun i : Fin n =>
      (Finset.univ.filter (fun j : Fin n => score i ≤ score j)).card ≤ k.val + 1)
    rejected.card = if b = k then k.val + 1 else a.val :=
  MindUpload.OpenRI.tiedPermutationRejectionCount_exact score hs a k b hab hblock
