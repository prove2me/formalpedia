-- Prove2me | solution 1 for YM192Core.right_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:41:24.466186+00:00
-- url     : https://prove2.me/submissions/ba6b46d9-e407-4c38-b04b-e3444ba75bc0

import Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c
import Theorems.hex_b5.hex_bb.Thm_YM192Core_mul_comm_c

open YM192Core

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := mul_comm_c (a + b) c
    _ = c * a + c * b := left_distrib_c c a b
    _ = a * c + b * c := Eq.trans (congrArg (· + c * b) (mul_comm_c c a)) (congrArg (a * c + ·) (mul_comm_c c b))
