-- Prove2me | solution 2 for Immanant3CycleRG.exact_psi3_r4_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:03:19.762777+00:00
-- url     : https://prove2.me/submissions/5d25f0a7-50a8-4fd5-80ca-b91e3d7b2639

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    (2 * 240 * (-48 : Int) = (-30) * 768) ∧
    (4 * 16800 * (0 : Int) = 0) ∧
    (8 * 22400 * (-6 : Int) = (-1400) * 768) := by
  decide
