-- Prove2me | solution 2 for SignedLaplacianCore.prism_mod0_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:05:00.549636+00:00
-- url     : https://prove2.me/submissions/db08777d-55ee-405a-bfe6-a4653c93b37c

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (r : Nat) (hr : 1 ≤ r) :
    (8 * r - 4) + 2 + 2 = 2 * (4 * r) := by
  omega
