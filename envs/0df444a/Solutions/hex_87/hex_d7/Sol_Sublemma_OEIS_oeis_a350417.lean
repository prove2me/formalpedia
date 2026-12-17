-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a350417
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:11.904648+00:00
-- url     : https://prove2.me/submissions/ffa4ba4c-2b4b-4a4c-bf83-167efc35cca5

import Mathlib
import Definitions.hex_dc.hex_98.Def_Sublemma_Rem_oeis_A350417

set_option autoImplicit false

open Problem

theorem solution : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7 := by
  aesop
