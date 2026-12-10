-- Prove2me | solution 1 for Immanant3CycleRG.exact_psi3_r4_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:01:25.024176+00:00
-- url     : https://prove2.me/submissions/a60e2a5d-29b8-4b2c-82b6-ffb6572623b6

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    (2 * 240 * (-48 : Int) = (-30) * 768) ∧
    (4 * 16800 * (0 : Int) = 0) ∧
    (8 * 22400 * (-6 : Int) = (-1400) * 768) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega
