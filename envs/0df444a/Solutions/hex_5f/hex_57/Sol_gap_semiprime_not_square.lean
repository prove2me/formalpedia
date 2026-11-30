-- Prove2me | solution 1 for gap_semiprime_not_square
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:35.69308+00:00
-- url     : https://prove2.me/submissions/8083d461-ce5f-450c-a3cc-c82bf06e3d71

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem solution (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ¬∃ x, x ^ 2 = n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  rintro ⟨x, hx⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hsq : Squarefree (p * (p + k)) :=
    gap_semiprime_squarefree k _ hk ⟨p, hp, hq, rfl⟩
  have hx1 : IsUnit x := hsq x (by rw [← hx, pow_two])
  have hx' : x = 1 := Nat.isUnit_iff.mp hx1
  rw [hx', one_pow] at hx
  nlinarith [hp2, Nat.zero_le k]
