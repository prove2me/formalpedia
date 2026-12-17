-- Prove2me | solution 1 for Sublemma.MO.mo_194961
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:09.965756+00:00
-- url     : https://prove2.me/submissions/67594fcb-4497-4a04-8662-df90d4e6a9ad

import Mathlib

set_option autoImplicit false

theorem solution : Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2 := by
  decide
