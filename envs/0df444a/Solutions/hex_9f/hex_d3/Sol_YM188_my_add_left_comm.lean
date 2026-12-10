-- Prove2me | solution 1 for YM188.my_add_left_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:43:01.541606+00:00
-- url     : https://prove2.me/submissions/9b686409-528e-40d9-9665-9913699852ae

import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc
import Theorems.hex_9e.hex_ad.Thm_YM188_my_add_comm

open YM188

theorem solution (a b c : Nat) : a + (b + c) = b + (a + c) :=
  Eq.trans (Eq.symm (my_add_assoc a b c))
    (Eq.trans (congrArg (fun x => x + c) (my_add_comm a b)) (my_add_assoc b a c))
