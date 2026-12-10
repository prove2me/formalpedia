-- Prove2me | solution 1 for YM188.my_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:41:55.287547+00:00
-- url     : https://prove2.me/submissions/c760e2b1-2d9c-4bde-bd04-44f21e95f96e

import Theorems.hex_8b.hex_f4.Thm_YM188_my_mul_add
import Theorems.hex_20.hex_71.Thm_YM188_my_mul_comm

open YM188

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (my_mul_comm (a + b) c)
    (Eq.trans (my_mul_add c a b)
      (Eq.trans (congrArg (fun x => x + c * b) (my_mul_comm c a))
        (congrArg (fun x => a * c + x) (my_mul_comm c b))))
