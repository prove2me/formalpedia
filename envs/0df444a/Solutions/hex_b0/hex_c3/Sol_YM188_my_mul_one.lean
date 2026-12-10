-- Prove2me | solution 1 for YM188.my_mul_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:42:45.016372+00:00
-- url     : https://prove2.me/submissions/3f139b24-f591-418b-b90e-677add2dc9c0

import Theorems.hex_52.hex_6b.Thm_YM188_my_zero_add

open YM188

theorem solution (a : Nat) : a * 1 = a :=
  my_zero_add a
