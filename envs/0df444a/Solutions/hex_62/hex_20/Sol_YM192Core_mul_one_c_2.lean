-- Prove2me | solution 2 for YM192Core.mul_one_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:41:58.304613+00:00
-- url     : https://prove2.me/submissions/4fee821c-7eb6-4c30-9dd4-cbf64d224c44

import Theorems.hex_f8.hex_f1.Thm_YM192Core_zero_add_c

open YM192Core

theorem solution (a : Nat) : a * 1 = a := zero_add_c a
