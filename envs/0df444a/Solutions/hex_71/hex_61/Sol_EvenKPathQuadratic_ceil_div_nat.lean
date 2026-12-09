-- Prove2me | solution 1 for EvenKPathQuadratic.ceil_div_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:24:44.848499+00:00
-- url     : https://prove2.me/submissions/511f7494-455c-4c20-af15-976e3ceb9441

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem solution (m a : Nat) (hm : m ≥ 1) :
    (a + m - 1) / m = if a % m = 0 then a / m else a / m + 1 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.add_sub_cancel, Nat.div_one, Nat.mod_one, ↓reduceIte]
  have hmpos : 0 < m := by omega
  have hdiv : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hlt : a % m < m := Nat.mod_lt a hmpos
  match hr : a % m with
  | 0 =>
    simp only [↓reduceIte]
    have h1 : a + m - 1 = (m - 1) + m * (a / m) := by omega
    rw [h1, Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.zero_add]
  | r' + 1 =>
    have hne : ¬ (r' + 1 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have h1 : a + m - 1 = r' + m * (a / m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt (by omega : r' < m), Nat.zero_add]
