-- Prove2me | solution 1 for ModPHammingCapacity.bar_deg_p3_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:32:54.421681+00:00
-- url     : https://prove2.me/submissions/2038daf0-88f8-4d05-8fcb-20dda9b321e6

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem inv_aux (n : Nat) :
    ∃ a b : Int, zwPow (1, 1) n = (a, b) ∧
      (((a = 1 ∧ b = 0) ∧ ((2 ^ n : Nat) : Int) % 3 = 1) ∨
       ((a = 1 ∧ b = 1) ∧ ((2 ^ n : Nat) : Int) % 3 = 2) ∨
       ((a = 0 ∧ b = 1) ∧ ((2 ^ n : Nat) : Int) % 3 = 1) ∨
       ((a = -1 ∧ b = 0) ∧ ((2 ^ n : Nat) : Int) % 3 = 2) ∨
       ((a = -1 ∧ b = -1) ∧ ((2 ^ n : Nat) : Int) % 3 = 1) ∨
       ((a = 0 ∧ b = -1) ∧ ((2 ^ n : Nat) : Int) % 3 = 2)) := by
  induction n with
  | zero => exact ⟨1, 0, by simp [zwPow], Or.inl ⟨⟨rfl, rfl⟩, by decide⟩⟩
  | succ k ih =>
    obtain ⟨a, b, h, hc⟩ := ih
    refine ⟨a - b, a, ?_, ?_⟩
    · simp only [zwPow, h, zwMul]; congr 1 <;> omega
    · have : ((2 ^ (k+1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by rw [Nat.pow_succ]; push_cast; omega
      rw [this]
      generalize ((2 ^ k : Nat) : Int) = t at hc ⊢
      rcases hc with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;>
        subst h1 h2 <;> omega

theorem solution (n : Nat) :
    2 * ((2 ^ n : Nat) : Int) - 2 ≤ 3 * barDegP3 n := by
  obtain ⟨a, b, h, hc⟩ := inv_aux n
  unfold barDegP3
  rw [h]
  simp only [zwTrace]
  generalize ((2 ^ n : Nat) : Int) = t at hc ⊢
  omega
