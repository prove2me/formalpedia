-- Prove2me | solution 1 for P06_WeightedTreeLeafMassBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:10:42.258208+00:00
-- url     : https://prove2.me/submissions/b247a722-2557-4c51-a666-11b2c1a9d2d1

import Definitions.hex_45.hex_47.Def_P06_WeightedTreeMassModel
import Theorems.hex_31.hex_f2.Thm_P06_WeightedTreeWitness

open P06WeightedWitness P06WeightedMass

private theorem joinMass (a b : ℕ) :
    2 ^ (max (max a b) (min a b + 1)) ≤ 2^a + 2^b := by
  by_cases he : a = b
  · subst b
    simp only [max_self, min_self, Nat.max_eq_right (Nat.le_succ _), Nat.pow_succ]
    simp [Nat.mul_succ, Nat.mul_zero]
  · by_cases hab : a ≤ b
    · have h : max (max a b) (min a b + 1) = b := by omega
      rw [h]
      exact Nat.le_add_left (2 ^ b) (2 ^ a)
    · have h : max (max a b) (min a b + 1) = a := by omega
      rw [h]
      exact Nat.le_add_right (2 ^ a) (2 ^ b)

private theorem capacity (t : Tree) : 2 ^ weight t ≤ leafMass t := by
  induction t with
  | leaf w => rfl
  | fork l r hl hr =>
    exact Nat.le_trans (joinMass (weight l) (weight r)) (Nat.add_le_add hl hr)

theorem solution : P06WeightedMass.Statement := by
  intro t
  refine ⟨capacity t, ?_⟩
  intro k hk
  exact Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ((P06_WeightedTreeWitness t k).mp hk)) (capacity t)

#print axioms solution
