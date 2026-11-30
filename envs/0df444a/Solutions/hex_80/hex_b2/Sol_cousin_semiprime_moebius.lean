-- Prove2me | solution 1 for cousin_semiprime_moebius
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:25.715847+00:00
-- url     : https://prove2.me/submissions/7c44ff8c-3ea0-4cd6-b829-0b9491832a79

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_bd.hex_4e.Thm_gap_semiprime_moebius

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ArithmeticFunction.moebius n = 1 :=
  gap_semiprime_moebius 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
