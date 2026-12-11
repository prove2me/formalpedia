-- Prove2me | solution 1 for BornRigidity.choose_absorb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:33:18.891641+00:00
-- url     : https://prove2.me/submissions/6d5b9998-508b-470f-b630-d558cd08ee69

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h0 : ∀ m, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [choose, ih]; omega
    simp only [choose, h0]
    omega
  | n + 1, k + 1 => by
    have ih1 := solution n k
    have ih2 := solution n (k + 1)
    change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
           (n + 2) * choose (n + 1) (k + 1)
    have hmul : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) + (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add, Nat.add_mul (k + 1) 1]
      simp
    rw [hmul, ih1, ih2]
    have hstep : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    have hsplit : (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1) =
        (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
      rw [Nat.mul_add]
      omega
    rw [hsplit, ← hstep, Nat.add_mul (n + 1) 1]
    simp
