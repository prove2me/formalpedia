-- Prove2me | solution 1 for SkewKasteleynCore.prism_mod4_2_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:09:51.024285+00:00
-- url     : https://prove2.me/submissions/62625872-1584-4212-89f7-7fbca43ac950

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r : Nat) :
    fib (2 * r + 1) ∣ 5 * fib (2 * r + 1) :=
  Nat.dvd_mul_left (fib (2 * r + 1)) 5
