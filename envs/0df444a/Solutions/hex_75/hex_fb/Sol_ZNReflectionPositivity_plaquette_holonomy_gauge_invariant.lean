-- Prove2me | solution 1 for ZNReflectionPositivity.plaquette_holonomy_gauge_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:23:17.133602+00:00
-- url     : https://prove2.me/submissions/5d802485-810e-48a0-b6f0-82465adb05b0

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (N : Int) (u1 u2 u3 u4 l1 l2 l3 l4 : Int) :
    ((u1 + l1 - l2) + (u2 + l2 - l3) - (u3 + l4 - l3) - (u4 + l1 - l4)) % N =
      (u1 + u2 - u3 - u4) % N := by
  congr 1; grind
