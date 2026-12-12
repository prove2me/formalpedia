-- Prove2me | solution 1 for PlancherelHookResolventSharp.central_binomial_second_moment_kernel_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:14:31.813752+00:00
-- url     : https://prove2.me/submissions/2e81e18c-b578-4f27-b719-686e9343b1d6

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution :
    ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all
      (fun m => secondMomentSum m == m * (2 ^ (2 * m - 1))) = true := by
  decide
