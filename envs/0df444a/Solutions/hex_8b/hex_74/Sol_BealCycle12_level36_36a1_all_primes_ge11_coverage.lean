-- Prove2me | solution 1 for BealCycle12.level36_36a1_all_primes_ge11_coverage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:48:49.823401+00:00
-- url     : https://prove2.me/submissions/7fb4dc4a-b572-46cf-aa83-06fb382e4852

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution (p : Nat) (hp : p >= 11) (hp3 : p % 3 ≠ 0) :
    (p = 13) ∨
    (p % 3 = 1 ∧ p ≠ 13) ∨
    (p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13) := by
  if h13 : p = 13 then
    exact Or.inl h13
  else if hm1 : p % 3 = 1 then
    exact Or.inr (Or.inl ⟨hm1, h13⟩)
  else
    have hlt : p % 3 < 3 := Nat.mod_lt p (by decide)
    have hm2 : p % 3 = 2 := by
      cases h : p % 3 with
      | zero => exact False.elim (hp3 h)
      | succ k =>
        cases k with
        | zero => exact False.elim (hm1 h)
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ m =>
            rw [h] at hlt
            exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 m) hlt)
    exact Or.inr (Or.inr ⟨hm2,
      fun h => by subst h; exact Nat.not_le_of_gt (by decide : 2 < 11) hp,
      fun h => by subst h; exact Nat.not_le_of_gt (by decide : 3 < 11) hp,
      fun h => by subst h; exact Nat.not_le_of_gt (by decide : 5 < 11) hp,
      fun h => by subst h; exact Nat.not_le_of_gt (by decide : 7 < 11) hp,
      h13⟩)
