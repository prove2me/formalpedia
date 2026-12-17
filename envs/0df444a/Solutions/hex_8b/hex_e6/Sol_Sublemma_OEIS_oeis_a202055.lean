-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a202055
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:46.70176+00:00
-- url     : https://prove2.me/submissions/9c57f003-3354-44c0-b866-5e7cdc99d331

import Mathlib
import Definitions.hex_7d.hex_41.Def_Sublemma_Rem_oeis_A202055

set_option autoImplicit false

open Problem

theorem solution : ∀ n : ℕ, a n =
  match n with
  | 1 => 100
  | 2 => 476425
  | 3 => 800
  | 4 => 46823500
  | 5 => 152945
  | 6 => 1304261335
  | 7 => 128375
  | 8 => 17793340084
  | _ => 0 := by
  (intros; aesop)
