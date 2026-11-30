-- Prove2me | solution 2 for Nikodym.LowerBound.le_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:30.034316+00:00
-- url     : https://prove2.me/submissions/9d99ae93-e02f-48a7-b3d4-8c4f2ea077b8

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem solution (a M L : ℕ) (hL : 0 < L) (hLM : L ≤ M) :
    a ≤ a * M / L + 1 := by
  have h1 : a * L / L ≤ a * M / L := Nat.div_le_div_right (Nat.mul_le_mul_left a hLM)
  rw [Nat.mul_div_cancel a hL] at h1
  omega

