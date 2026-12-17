-- Prove2me | solution 1 for Sublemma.MO.mo_219947
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:21.806569+00:00
-- url     : https://prove2.me/submissions/cf3655e2-b972-4c4d-a8e2-3d8bd9f5af8e

import Mathlib
import Definitions.hex_ab.hex_b2.Def_Sublemma_Rem_mo_219947

set_option autoImplicit false

open Problem

theorem solution :
    ([2, 3, 5, 7, 11, 13, 17, 19].flatMap fun p =>
      (([2, 3, 5, 7, 11, 13, 17, 19].filter fun q => p ≤ q).map fun q =>
        (prodSet p q).card)) =
    [1, 2, 4, 6, 10, 12, 16, 18, 3, 6, 9, 15, 18, 24, 27, 9, 15, 24, 29, 38, 44,
     18, 32, 39, 53, 60, 42, 56, 77, 89, 59, 87, 102, 97, 120, 123] := by
  decide +kernel
