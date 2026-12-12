-- Prove2me | solution 1 for PlancherelHookResolventSharp.wn_order5_vanishing_coeff_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:09:45.954961+00:00
-- url     : https://prove2.me/submissions/19a14c33-7a9b-4c15-af0b-6b3154e6c3cb

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (n : Int) :
    (-n^4 - 10*n^3 - 35*n^2 - 50*n - 24)
    + (5*n^4 + 44*n^3 + 121*n^2 + 94*n - 24)
    + (-10*n^4 - 92*n^3 - 255*n^2 - 131*n + 228)
    + (10*n^4 + 112*n^3 + 437*n^2 + 668*n + 288)
    + (-5*n^4 - 74*n^3 - 418*n^2 - 1081*n - 1093)
    + (n^4 + 20*n^3 + 150*n^2 + 500*n + 625) = 0 := by
  omega
