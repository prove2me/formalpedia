-- Prove2me | solution 1 for cousin_semiprime_no_primitive_root
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:28.940629+00:00
-- url     : https://prove2.me/submissions/5ed2012c-1e9c-42d9-9dd7-2a7efda3901c

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_38.hex_c9.Thm_gap_semiprime_no_primitive_root

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ g : ZMod n, IsPrimitiveRoot g (Nat.totient n) :=
  gap_semiprime_no_primitive_root 4 n (by norm_num) (by norm_num)
    ((gap_semiprime_four_iff n).mp h)
