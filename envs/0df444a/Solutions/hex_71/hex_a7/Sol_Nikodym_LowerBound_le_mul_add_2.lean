-- Prove2me | solution 2 for Nikodym.LowerBound.le_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:28.589428+00:00
-- url     : https://prove2.me/submissions/e4451b13-0319-474f-b54c-a933861bf64c

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem solution (a M L : ℕ) (hLM : L ≤ M) :
    a * M + L ≤ (a + 1) * M := by
  rw [add_mul, one_mul]
  omega

