-- Prove2me | solution 1 for OV82.succ_mul_binom_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:40:44.382106+00:00
-- url     : https://prove2.me/submissions/b8d131e3-b56f-4928-be97-c56cb2e196f6

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_62.hex_e4.Thm_OV82_binom_one

open OV82

theorem solution (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_one (n + 2)]
      have h0 : binom (n + 1) 0 = 1 := rfl
      rw [h0]; omega
    | succ k' =>
      have hp : binom (n + 2) (k' + 2) = binom (n + 1) (k' + 1) + binom (n + 1) (k' + 2) := rfl
      rw [hp, Nat.mul_add]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hsplit : (k' + 2) * binom (n + 1) (k' + 1) =
          (k' + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        have hk2 : k' + 2 = (k' + 1) + 1 := rfl
        rw [hk2, Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hp2 : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
      rw [hp2]
      have hstep : ∀ x, (n + 2) * x = (n + 1) * x + x := fun x => by
        have hn2 : n + 2 = (n + 1) + 1 := rfl
        rw [hn2, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add, hstep (binom n k'), hstep (binom n (k' + 1))]
      omega
