-- Prove2me | solution 1 for Sublemma.MO.mo_234111
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:44.641367+00:00
-- url     : https://prove2.me/submissions/77744769-adbf-4c58-9390-935db234bfb0

import Mathlib
import Definitions.hex_ee.hex_42.Def_Sublemma_Rem_mo_234111

set_option autoImplicit false

open Problem

theorem solution : a 0 0 = 1 ∧ a 1 0 = 0 ∧
    ∀ m < 15, a (m + 2) 0 = (2 * ((m : ℤ) + 1) + 1) * a (m + 1) 0 + a m 0 := by
  decide +kernel
