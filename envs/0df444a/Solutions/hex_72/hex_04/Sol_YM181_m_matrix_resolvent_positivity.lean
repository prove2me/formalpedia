-- Prove2me | solution 1 for YM181.m_matrix_resolvent_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:17:36.666121+00:00
-- url     : https://prove2.me/submissions/44013024-40d9-4c5c-ad0e-1698f58e19b3

import Theorems.hex_be.hex_6e.Thm_YM181_lt_of_zero_lt_sub_c
import Theorems.hex_d8.hex_72.Thm_YM181_zero_lt_of_mul_pos_c

open YM181

theorem solution (lam r s w : Nat)
    (hw : 0 < w) (hcert : w ≤ lam * (r - s)) : s < r := by
  have hpos : 0 < lam * (r - s) := Nat.lt_of_lt_of_le hw hcert
  have hsub : 0 < r - s := zero_lt_of_mul_pos_c hpos
  exact lt_of_zero_lt_sub_c hsub
