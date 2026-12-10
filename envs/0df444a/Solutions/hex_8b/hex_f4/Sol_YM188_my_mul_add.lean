-- Prove2me | solution 1 for YM188.my_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:41:38.779792+00:00
-- url     : https://prove2.me/submissions/81d09e75-f123-439d-b483-86555185a705

import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc

open YM188

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | Nat.succ n =>
      have ih := solution a b n
      Eq.trans (congrArg (fun x => x + a) ih) (my_add_assoc (a * b) (a * n) a)
