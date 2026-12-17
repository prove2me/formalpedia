-- Prove2me | solution 1 for Sublemma.MO.mo_393440
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:49.193541+00:00
-- url     : https://prove2.me/submissions/570fee4c-2720-48ac-8fde-f3131b05d7fb

import Mathlib
import Definitions.hex_23.hex_e5.Def_Sublemma_Rem_mo_393440

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    (best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2) ∧
    (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4) ∧
    (best 3 3 = 7 ∧ best 3 4 = 8) ∧ best 4 4 = 11 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> decide +kernel
