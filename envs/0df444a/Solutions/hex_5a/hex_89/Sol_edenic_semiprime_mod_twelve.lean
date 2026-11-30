-- Prove2me | solution 1 for edenic_semiprime_mod_twelve
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-26T16:55:31.301669+00:00
-- url     : https://prove2.me/submissions/bb0a79a4-173e-497c-ba51-1c663bc10b30

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Theorems.hex_bf.hex_fb.Thm_edenic_semiprime_mod_four
import Theorems.hex_db.hex_aa.Thm_edenic_semiprime_mod_six

theorem solution (n : ℕ) (h : IsEdenicSemiprime n) :
    n % 12 = 11 ∨ n = 15 := by
  have h4 := edenic_semiprime_mod_four n h
  rcases edenic_semiprime_mod_six n h with h6 | h15
  · left
    omega
  · right
    exact h15

-- #48
