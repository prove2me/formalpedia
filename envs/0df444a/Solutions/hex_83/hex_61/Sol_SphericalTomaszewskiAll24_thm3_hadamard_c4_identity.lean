-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm3_hadamard_c4_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:50:49.980073+00:00
-- url     : https://prove2.me/submissions/422afefa-024f-4aeb-a91a-b13cc4645731

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (d : Int) :
    d - (d + 2) = -2 := by
  omega
