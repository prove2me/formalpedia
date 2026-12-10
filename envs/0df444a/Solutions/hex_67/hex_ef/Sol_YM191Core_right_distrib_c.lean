-- Prove2me | solution 1 for YM191Core.right_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:32:11.649379+00:00
-- url     : https://prove2.me/submissions/1e650896-c56b-46b4-b7ee-b5f7285e4b7a

import Theorems.hex_b9.hex_9d.Thm_YM191Core_left_distrib_c
import Theorems.hex_2c.hex_65.Thm_YM191Core_mul_comm_c

open YM191Core

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := mul_comm_c (a + b) c
    _ = c * a + c * b := left_distrib_c c a b
    _ = a * c + b * c :=
      Eq.trans (congrArg (· + c * b) (mul_comm_c c a)) (congrArg (a * c + ·) (mul_comm_c c b))
