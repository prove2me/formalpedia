-- Prove2me | solution 1 for YM187.concavity_defect_polynomial_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:31:42.174828+00:00
-- url     : https://prove2.me/submissions/5bdb5656-e963-4a9c-a39b-6e20efc6b638

import Theorems.hex_62.hex_b9.Thm_YM187_my_add_mul
import Theorems.hex_39.hex_18.Thm_YM187_my_mul_assoc
import Theorems.hex_22.hex_3b.Thm_YM187_my_mul_comm

open YM187

theorem solution (t S : Nat) (ht : t ≤ S) :
    (3 * t + 2 * S) * (3 * t + 2 * S) ≤ 25 * (S * S) := by
  have h0 : 3 * t ≤ 3 * S := Nat.mul_le_mul_left 3 ht
  have h1 : 3 * t + 2 * S ≤ 3 * S + 2 * S := Nat.add_le_add_right h0 (2 * S)
  have h1b : 3 * t + 2 * S ≤ 5 * S := Nat.le_trans h1 (Nat.le_of_eq (Eq.symm (my_add_mul 3 2 S)))
  have h2 : (3 * t + 2 * S) * (3 * t + 2 * S) ≤ (5 * S) * (5 * S) :=
    Nat.le_trans (Nat.mul_le_mul_left (3 * t + 2 * S) h1b) (Nat.mul_le_mul_right (5 * S) h1b)
  have h3a : (5 * S) * (5 * S) = 5 * (S * (5 * S)) := my_mul_assoc 5 S (5 * S)
  have h3b : S * (5 * S) = 5 * (S * S) :=
    Eq.trans (my_mul_comm S (5 * S)) (my_mul_assoc 5 S S)
  have h3c : 5 * (5 * (S * S)) = 25 * (S * S) := Eq.symm (my_mul_assoc 5 5 (S * S))
  have h3 : (5 * S) * (5 * S) = 25 * (S * S) :=
    Eq.trans h3a (Eq.trans (congrArg (5 * ·) h3b) h3c)
  exact Nat.le_trans h2 (Nat.le_of_eq h3)
