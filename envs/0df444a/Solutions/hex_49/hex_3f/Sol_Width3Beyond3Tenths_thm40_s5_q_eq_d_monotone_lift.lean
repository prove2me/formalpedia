-- Prove2me | solution 1 for Width3Beyond3Tenths.thm40_s5_q_eq_d_monotone_lift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:31:14.757707+00:00
-- url     : https://prove2.me/submissions/5ea44ed5-16c3-4208-86b8-8e34d6426a95

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right

open Width3Beyond3Tenths

theorem solution
    (S d q A : Int) (hA : 0 ≤ A) (hqd : q ≤ d)
    (h : (S - q) * A ≤ d * S) :
    (S - d) * A ≤ d * S :=
  Int.le_trans (int_mul_le_mul_nonneg_right hA (by omega)) h
