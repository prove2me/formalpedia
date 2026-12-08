-- Prove2me | solution 1 for SignedLaplacianCore.clique_single_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:59:56.795654+00:00
-- url     : https://prove2.me/submissions/d4e4864e-df52-4ce2-89e7-67c4df644816

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) (hn : 4 ≤ n) :
    3 + (n - 4) + 1 = n := by
  omega
