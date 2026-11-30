-- Prove2me | solution 1 for cousin_semiprime_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:32.335185+00:00
-- url     : https://prove2.me/submissions/533d2350-a467-42bd-a87e-484284af733a

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    Squarefree n :=
  gap_semiprime_squarefree 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
