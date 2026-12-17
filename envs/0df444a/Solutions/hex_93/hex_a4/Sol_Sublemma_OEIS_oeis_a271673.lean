-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a271673
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:06.031872+00:00
-- url     : https://prove2.me/submissions/0f38cd6b-7aec-4360-acc7-8da78ce737e7

import Mathlib
import Definitions.hex_e4.hex_71.Def_Sublemma_Rem_oeis_A271673

set_option autoImplicit false

open Problem

theorem solution :
    ∀ n : ℕ, 0 ≤ a n := by
  (intros; omega)
