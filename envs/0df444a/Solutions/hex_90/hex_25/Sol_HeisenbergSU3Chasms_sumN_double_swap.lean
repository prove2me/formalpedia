-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_double_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:27.7503+00:00
-- url     : https://prove2.me/submissions/6cdc38db-a85e-4e09-bd3b-e1f379a427b5

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Nat → Rat) :
    sumN n (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN n (fun i => f i j)) := by
  have add : ∀ (n : Nat) (f g : Nat → Rat), sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
    intro n f g
    induction n with
    | zero => simp [sumN]
    | succ k ih => simp only [sumN, ih]; ring
  have z : ∀ n, sumN n (fun _ => (0:Rat)) = 0 := by
    intro n; induction n with
    | zero => simp [sumN]
    | succ k ih => simp only [sumN, ih]; ring
  have key : ∀ M, sumN M (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN M (fun i => f i j)) := by
    intro M
    induction M with
    | zero => simp only [sumN]; rw [z]
    | succ k ih => simp only [sumN]; rw [ih, add]
  exact key n
