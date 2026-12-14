-- Prove2me | solution 3 for gap_semiprime_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:10.716117+00:00
-- url     : https://prove2.me/submissions/d6a2809e-f11a-4d2c-ac0c-4af1f0b0a947

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
theorem solution (n : ℕ) : IsGapSemiprime 2 n ↔ IsEdenicSemiprime n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsGapSemiprime; try unfold IsEdenicSemiprime; first | tauto | simp_all | grind | aesop)
