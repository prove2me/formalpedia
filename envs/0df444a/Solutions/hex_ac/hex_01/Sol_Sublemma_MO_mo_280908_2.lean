-- Prove2me | solution 2 for Sublemma.MO.mo_280908
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:44:59.468247+00:00
-- url     : https://prove2.me/submissions/6cd36604-3bf8-4e58-839a-89b65d835947

import Mathlib
import Definitions.hex_b3.hex_96.Def_Sublemma_Rem_mo_280908

set_option autoImplicit false

open Problem

theorem solution : ∀ a b c d : ℚ, a ≠ c → b ≠ d → a ≠ d → b ≠ c →
    cr a b c d * cr b a c d = 1 := by
  intro a b c d h1 h2 h3 h4
  have h1' := sub_ne_zero.mpr h1
  have h2' := sub_ne_zero.mpr h2
  have h3' := sub_ne_zero.mpr h3
  have h4' := sub_ne_zero.mpr h4
  unfold Problem.cr
  field_simp
