-- Prove2me | solution 1 for cousin_semiprime_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:52.422489+00:00
-- url     : https://prove2.me/submissions/3754e31b-0f9f-48e4-a124-2a410b7294f4

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_7e.hex_96.Thm_gap_semiprime_not_prime

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ¬n.Prime :=
  gap_semiprime_not_prime 4 n ((gap_semiprime_four_iff n).mp h)
