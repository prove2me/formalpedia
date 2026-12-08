-- Prove2me | solution 1 for SignedLaplacianCore.unicyclic_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:55:11.157387+00:00
-- url     : https://prove2.me/submissions/ceeb2f9d-6463-4dc0-a4fe-cd364cadc180

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) (hn : 4 ≤ n) :
    (n - 2) + 2 = n := by
  omega
