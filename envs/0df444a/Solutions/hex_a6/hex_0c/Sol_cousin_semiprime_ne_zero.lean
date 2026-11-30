-- Prove2me | solution 1 for cousin_semiprime_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T22:40:54.388883+00:00
-- url     : https://prove2.me/submissions/24191c88-e3a3-4ede-902d-5fe4e0781d91

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21

theorem solution (n : ℕ) (h : IsCousinSemiprime n) : n ≠ 0 := by
  have h21 : 21 ≤ n := cousin_semiprime_ge_21 n h
  omega

/-! # Family C: semiprime counting (C1–C6) -/
