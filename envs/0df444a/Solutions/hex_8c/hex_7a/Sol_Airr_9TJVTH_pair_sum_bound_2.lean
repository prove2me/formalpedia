-- Prove2me | solution 2 for Airr_9TJVTH.pair_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:00:02.722568+00:00
-- url     : https://prove2.me/submissions/78090e47-27c5-406d-af88-b359127dcef9

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_b2.hex_78.Thm_Airr_9TJVTH_add_le_add_z
import Theorems.hex_b5.hex_f9.Thm_Airr_9TJVTH_add_mul_z
import Theorems.hex_18.hex_16.Thm_Airr_9TJVTH_am_gm_sq_z

open Airr_9TJVTH

theorem solution (a : Nat) : ∀ xs : List Nat, 2 * (a * sumList xs) ≤ xs.length * (a * a) + sumSq xs
  | [] => by
    change 2 * (a * 0) ≤ 0 * (a * a) + 0
    have h1 : 2 * (a * 0) = 0 := rfl
    have h2 : 0 * (a * a) + 0 = 0 := by
      calc
        0 * (a * a) + 0 = 0 * (a * a) := rfl
        _ = (a * a) * 0 := Nat.mul_comm 0 (a * a)
        _ = 0 := rfl
    rw [h1, h2]
    exact Nat.le.refl
  | b :: rest => by
    have ih := solution a rest
    have hstep := am_gm_sq_z a b
    have hcomb := add_le_add_z hstep ih
    have hlhs : 2 * (a * (b + sumList rest)) = 2 * (a * b) + 2 * (a * sumList rest) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hrhs : (a * a + b * b) + (rest.length * (a * a) + sumSq rest)
              = (rest.length + 1) * (a * a) + (b * b + sumSq rest) := by
      calc
        (a * a + b * b) + (rest.length * (a * a) + sumSq rest)
            = a * a + (b * b + (rest.length * (a * a) + sumSq rest)) := Nat.add_assoc _ _ _
        _ = a * a + ((b * b + rest.length * (a * a)) + sumSq rest) := congrArg (a * a + ·) (Nat.add_assoc _ _ _).symm
        _ = a * a + ((rest.length * (a * a) + b * b) + sumSq rest) := congrArg (fun t => a * a + (t + sumSq rest)) (add_comm_z _ _)
        _ = a * a + (rest.length * (a * a) + (b * b + sumSq rest)) := congrArg (a * a + ·) (Nat.add_assoc _ _ _)
        _ = (a * a + rest.length * (a * a)) + (b * b + sumSq rest) := (Nat.add_assoc _ _ _).symm
        _ = (rest.length * (a * a) + a * a) + (b * b + sumSq rest) := congrArg (· + _) (add_comm_z _ _)
        _ = (rest.length + 1) * (a * a) + (b * b + sumSq rest) := by
            rw [add_mul_z rest.length 1 (a * a), Nat.one_mul]
    change 2 * (a * (b + sumList rest)) ≤ (rest.length + 1) * (a * a) + (b * b + sumSq rest)
    rw [hlhs]
    exact hrhs ▸ hcomb
