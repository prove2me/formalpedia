-- Prove2me | solution 1 for cousin_semiprime_not_perfect_power
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T22:41:02.772472+00:00
-- url     : https://prove2.me/submissions/1d369bb4-5452-4056-b6cc-07c650d6139b

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_04.hex_12.Thm_gap_semiprime_not_perfect_power

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ a m : ℕ, 2 ≤ m ∧ a ^ m = n :=
  gap_semiprime_not_perfect_power 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
