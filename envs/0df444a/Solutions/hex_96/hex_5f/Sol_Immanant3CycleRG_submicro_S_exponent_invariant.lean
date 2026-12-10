-- Prove2me | solution 1 for Immanant3CycleRG.submicro_S_exponent_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:58:30.48451+00:00
-- url     : https://prove2.me/submissions/4ffbd188-dcff-4e3c-95f2-a44b5ba7eecc

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (c v j : Nat) (hj : 3 * j ≤ c) :
    2 * (c - 3 * j) + 3 * (v + 2 * j) = 2 * c + 3 * v := by
  omega
