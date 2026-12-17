-- Prove2me | solution 1 for Sublemma.MO.mo_43774
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:28.450049+00:00
-- url     : https://prove2.me/submissions/912287cb-6e88-485b-81f1-6c20c9f91dda

import Mathlib
import Definitions.hex_89.hex_15.Def_Sublemma_Rem_mo_43774

set_option autoImplicit false

open Problem

theorem solution : (List.range 20).map (fun i => r (i + 1)) =
    [12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24] := by
  decide +kernel
