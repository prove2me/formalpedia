-- Prove2me | solution 1 for cousin_semiprime_not_perfect
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T22:40:58.746344+00:00
-- url     : https://prove2.me/submissions/8521a296-7b87-4b1d-b9f8-6dcdea91fd38

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a5.hex_6c.Thm_gap_semiprime_not_perfect

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ¬Nat.Perfect n := by
  have h21 : 21 ≤ n := cousin_semiprime_ge_21 n h
  exact gap_semiprime_not_perfect 4 n (by omega) ((gap_semiprime_four_iff n).mp h)
