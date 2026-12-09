-- Prove2me | solution 1 for Airr_8XVA1F.le_mul_of_pos_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:41:15.563673+00:00
-- url     : https://prove2.me/submissions/8f4ee8a8-dc3c-433a-bc5a-7f22891df7ef

import Theorems.hex_43.hex_d3.Thm_Airr_8XVA1F_le_add_right_z

open Airr_8XVA1F

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a * (b + 1)
  | 0 => by
    have h : a * 1 = a := by
      calc
        a * 1 = a * 0 + a := rfl
        _ = 0 + a := rfl
        _ = a := Nat.zero_add a
    exact h.symm ▸ Nat.le.refl
  | b + 1 => by
    have ih := solution a b
    have hstep : a * (b + 1) ≤ a * (b + 1) + a := le_add_right_z _ a
    have heq : a * (b + 1) + a = a * (b + 2) := rfl
    have htrans : ∀ x y z : Nat, x ≤ y → y ≤ z → x ≤ z := by
      intro x y z h1 h2
      induction h2 with
      | refl => exact h1
      | step _ iht => exact Nat.le.step iht
    exact heq ▸ htrans a (a * (b + 1)) (a * (b + 1) + a) ih hstep
