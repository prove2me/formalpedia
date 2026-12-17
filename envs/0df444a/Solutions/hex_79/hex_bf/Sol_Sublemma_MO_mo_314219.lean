-- Prove2me | solution 1 for Sublemma.MO.mo_314219
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:30.863956+00:00
-- url     : https://prove2.me/submissions/d456e2f5-2819-4c91-afed-9246b15e0374

import Mathlib
import Definitions.hex_b1.hex_b8.Def_Sublemma_Rem_mo_314219

set_option autoImplicit false

open Problem

open Problem

theorem solution : ∀ m ∈ Finset.Icc 2 4, ∀ n ∈ Finset.range 8, Ident m n := by
  decide +kernel
