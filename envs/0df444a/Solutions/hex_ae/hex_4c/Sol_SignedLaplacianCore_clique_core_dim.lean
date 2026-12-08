-- Prove2me | solution 1 for SignedLaplacianCore.clique_core_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:58:16.566482+00:00
-- url     : https://prove2.me/submissions/bc6a6d52-1df1-4954-bdd0-38544ef2acc1

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n m : Nat) (hm : 2 ≤ m) (hnm : m + 2 ≤ n) :
    (m - 2) + (n - m - 2) + 4 = n := by
  omega
