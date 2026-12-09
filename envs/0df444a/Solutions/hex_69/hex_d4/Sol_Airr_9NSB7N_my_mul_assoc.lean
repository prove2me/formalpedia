-- Prove2me | solution 1 for Airr_9NSB7N.my_mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:04:26.405281+00:00
-- url     : https://prove2.me/submissions/c133d6d6-61a1-4979-b0e6-78bb35f8bcd3

import Theorems.hex_76.hex_e5.Thm_Airr_9NSB7N_my_mul_add_right
import Theorems.hex_9f.hex_d2.Thm_Airr_9NSB7N_my_zero_mul

open Airr_9NSB7N

theorem solution (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero =>
    have hL : 0 * b * c = 0 := Eq.trans (congrArg (fun x => x * c) (my_zero_mul b)) (my_zero_mul c)
    have hR : 0 * (b * c) = 0 := my_zero_mul (b * c)
    exact Eq.trans hL (Eq.symm hR)
  | succ k ih =>
    have h1 : (k + 1) * b = k * b + b :=
      Eq.trans (my_mul_add_right k 1 b) (congrArg (fun x => k * b + x) (Nat.one_mul b))
    have h2 : (k + 1) * b * c = (k * b + b) * c := congrArg (fun x => x * c) h1
    have h3 : (k * b + b) * c = k * b * c + b * c := my_mul_add_right (k * b) b c
    have h4 : k * b * c + b * c = k * (b * c) + b * c := congrArg (fun x => x + b * c) ih
    have h5 : (k + 1) * (b * c) = k * (b * c) + b * c :=
      Eq.trans (my_mul_add_right k 1 (b * c)) (congrArg (fun x => k * (b * c) + x) (Nat.one_mul (b * c)))
    exact Eq.trans h2 (Eq.trans h3 (Eq.trans h4 (Eq.symm h5)))
