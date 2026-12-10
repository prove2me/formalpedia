-- Prove2me | solution 1 for YM188.my_mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:42:11.995981+00:00
-- url     : https://prove2.me/submissions/622cd18a-764c-48e1-b20d-b3ead16fed84

import Theorems.hex_8b.hex_f4.Thm_YM188_my_mul_add

open YM188

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | Nat.succ n =>
      have ih := solution a b n
      Eq.trans (congrArg (fun x => x + a * b) ih) (Eq.symm (my_mul_add a (b * n) b))
