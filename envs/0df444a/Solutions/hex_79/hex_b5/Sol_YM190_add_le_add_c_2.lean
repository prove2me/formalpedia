-- Prove2me | solution 2 for YM190.add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:51:38.133666+00:00
-- url     : https://prove2.me/submissions/f3ed44d8-0975-4680-8fd6-53290396f540

import Theorems.hex_ca.hex_4e.Thm_YM190_add_le_add_left_c
import Theorems.hex_d3.hex_b7.Thm_YM190_add_le_add_right_c
import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c

open YM190

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_c (add_le_add_right_c h1 c) (add_le_add_left_c h2 b)
