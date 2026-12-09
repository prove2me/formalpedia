-- Prove2me | solution 1 for YM193Core.right_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:51:00.095924+00:00
-- url     : https://prove2.me/submissions/321933c5-5cc1-44ef-beb0-aaeedb71493c

import Theorems.hex_4e.hex_f6.Thm_YM193Core_left_distrib_c
import Theorems.hex_70.hex_15.Thm_YM193Core_mul_comm_c

open YM193Core

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := mul_comm_c (a + b) c
    _ = c * a + c * b := left_distrib_c c a b
    _ = a * c + b * c := Eq.trans (congrArg (· + c * b) (mul_comm_c c a)) (congrArg (a * c + ·) (mul_comm_c c b))
