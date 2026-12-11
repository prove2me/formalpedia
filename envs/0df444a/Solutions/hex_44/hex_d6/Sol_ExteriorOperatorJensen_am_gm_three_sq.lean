-- Prove2me | solution 1 for ExteriorOperatorJensen.am_gm_three_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:06:08.788127+00:00
-- url     : https://prove2.me/submissions/8ad75bb2-bf8b-4db7-8641-bfb75d427aa4

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Theorems.hex_d4.hex_28.Thm_ExteriorOperatorJensen_two_mul_le_sq_add_sq

open ExteriorOperatorJensen

theorem solution (a b c : Int) : a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  have h1 := two_mul_le_sq_add_sq a b
  have h2 := two_mul_le_sq_add_sq b c
  have h3 := two_mul_le_sq_add_sq c a
  omega
