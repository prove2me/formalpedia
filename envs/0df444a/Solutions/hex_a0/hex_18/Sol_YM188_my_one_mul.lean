-- Prove2me | solution 1 for YM188.my_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:42:28.55923+00:00
-- url     : https://prove2.me/submissions/9564082f-cd4b-4898-8773-b9ca6859ab2a

import Theorems.hex_20.hex_71.Thm_YM188_my_mul_comm
import Theorems.hex_52.hex_6b.Thm_YM188_my_zero_add

open YM188

theorem solution (a : Nat) : 1 * a = a :=
  Eq.trans (my_mul_comm 1 a) (my_zero_add a)
