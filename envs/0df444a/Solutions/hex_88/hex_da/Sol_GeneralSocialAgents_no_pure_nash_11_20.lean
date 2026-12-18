-- Prove2me | solution 1 for GeneralSocialAgents.no_pure_nash_11_20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:34:12.277944+00:00
-- url     : https://prove2.me/submissions/15a7128a-f74b-4c61-8b9b-4784cf2f9d33

import Definitions.hex_dc.hex_5c.Def_GeneralSocialAgents_moneyRequestGame

namespace GeneralSocialAgents.NashAux

/-- The payoff of the 11-20 game as a natural number. -/
def mp (a b : ℕ) : ℕ := a + if a + 1 = b then 20 else 0

lemma moneyPayoff_eq (a b : ℕ) : moneyPayoff a b = ((mp a b : ℕ) : ℝ) := by
  unfold moneyPayoff mp
  split_ifs <;> push_cast <;> ring

lemma u₁_le_iff (a a' b : Request) :
    moneyRequestGame.u₁ a' b ≤ moneyRequestGame.u₁ a b ↔ mp a'.val b.val ≤ mp a.val b.val := by
  show moneyPayoff a'.val b.val ≤ moneyPayoff a.val b.val ↔ _
  rw [moneyPayoff_eq, moneyPayoff_eq]
  exact Nat.cast_le

lemma u₁_lt_iff (a a' b : Request) :
    moneyRequestGame.u₁ a' b < moneyRequestGame.u₁ a b ↔ mp a'.val b.val < mp a.val b.val := by
  show moneyPayoff a'.val b.val < moneyPayoff a.val b.val ↔ _
  rw [moneyPayoff_eq, moneyPayoff_eq]
  exact Nat.cast_lt

lemma br₂_iff (a b : Request) :
    moneyRequestGame.IsBestResponse₂ b a ↔ moneyRequestGame.IsBestResponse₁ a b := Iff.rfl

lemma br₁_iff_of_gt (a b : Request) (hb : 11 < b.val) :
    moneyRequestGame.IsBestResponse₁ a b ↔ a.val + 1 = b.val := by
  obtain ⟨a, ha1, ha2⟩ := a
  obtain ⟨b, hb1, hb2⟩ := b
  simp only at hb ⊢
  constructor
  · intro h
    have := (u₁_le_iff _ _ _).1 (h ⟨b - 1, by omega, by omega⟩)
    simp only [mp] at this
    split_ifs at this <;> omega
  · intro h a'
    obtain ⟨c, hc1, hc2⟩ := a'
    rw [u₁_le_iff]
    simp only [mp]
    split_ifs <;> omega

lemma br₁_of_eq_11 (a b : Request) (hb : b.val = 11) (h : moneyRequestGame.IsBestResponse₁ a b) :
    a.val = 20 := by
  obtain ⟨a, ha1, ha2⟩ := a
  obtain ⟨b, hb1, hb2⟩ := b
  simp only at hb ⊢
  have := (u₁_le_iff _ _ _).1 (h ⟨20, by omega, by omega⟩)
  simp only [mp] at this
  split_ifs at this <;> omega

end GeneralSocialAgents.NashAux

open GeneralSocialAgents GeneralSocialAgents.NashAux in
theorem solution :
    (∀ a b : Request, ¬ moneyRequestGame.IsPureNashEquilibrium a b) ∧
    (∀ a b : Request, 11 < b.val →
      (moneyRequestGame.IsBestResponse₁ a b ↔ a.val + 1 = b.val) ∧
      (moneyRequestGame.IsBestResponse₂ b a ↔ a.val + 1 = b.val)) ∧
    (∀ a b : Request, b.val = 11 → a.val ≠ 11 →
      moneyRequestGame.u₁ b b < moneyRequestGame.u₁ a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨h1, h2⟩
    -- h2 : b is a best response of player 2 to a, i.e. a best response of player 1 to a
    have h2' : moneyRequestGame.IsBestResponse₁ b a := h2
    have ha := a.2
    have hb := b.2
    by_cases hb11 : b.val = 11
    · have := br₁_of_eq_11 a b hb11 h1
      have := (br₁_iff_of_gt b a (by omega)).1 h2'
      omega
    · have hab := (br₁_iff_of_gt a b (by omega)).1 h1
      by_cases ha11 : a.val = 11
      · have := br₁_of_eq_11 b a ha11 h2'
        omega
      · have := (br₁_iff_of_gt b a (by omega)).1 h2'
        omega
  · intro a b hb
    exact ⟨br₁_iff_of_gt a b hb, (br₂_iff a b).trans (br₁_iff_of_gt a b hb)⟩
  · intro a b hb ha
    rw [u₁_lt_iff]
    obtain ⟨a, ha1, ha2⟩ := a
    obtain ⟨b, hb1, hb2⟩ := b
    simp only at hb ha ⊢
    simp only [mp]
    split_ifs <;> omega
