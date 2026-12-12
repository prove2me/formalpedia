-- Prove2me | solution 2 for StabilizerExtentGeometry.strange_strictly_above_mana_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:10:02.258896+00:00
-- url     : https://prove2.me/submissions/ed3a7b2a-e269-44d6-a7f3-07b36e2ec83d

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    ∀ n : Nat, 1 ≤ n → 5 ^ n < 3 ^ n * (3 ^ (n / 2) * 2 ^ (n % 2)) := by
  intro n hn
  match n with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have ih := solution (k + 1) (by omega)
    have hdiv : (k + 3) / 2 = (k + 1) / 2 + 1 := by omega
    have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
    rw [hdiv, hmod]
    have h5 : 5 ^ (k + 3) = 25 * 5 ^ (k + 1) := by
      have : k + 3 = (k + 1) + 2 := by omega
      rw [this, Nat.pow_add]; omega
    have h3 : 3 ^ (k + 3) * (3 ^ ((k + 1) / 2 + 1) * 2 ^ ((k + 1) % 2)) =
        27 * (3 ^ (k + 1) * (3 ^ ((k + 1) / 2) * 2 ^ ((k + 1) % 2))) := by
      have ha : 3 ^ (k + 3) = 9 * 3 ^ (k + 1) := by
        have : k + 3 = (k + 1) + 2 := by omega
        rw [this, Nat.pow_add]; omega
      have hb : 3 ^ ((k + 1) / 2 + 1) = 3 * 3 ^ ((k + 1) / 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [ha, hb]
      have h27 : (27 : Nat) = 9 * 3 := rfl
      rw [h27]; ac_rfl
    rw [h5, h3]
    omega
