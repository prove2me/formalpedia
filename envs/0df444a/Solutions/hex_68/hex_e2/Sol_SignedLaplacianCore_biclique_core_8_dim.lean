-- Prove2me | solution 1 for SignedLaplacianCore.biclique_core_8_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:01:59.68859+00:00
-- url     : https://prove2.me/submissions/907b25bf-8034-4f2a-a2fe-3ced6c21adef

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (a b r s : Nat)
    (hr : 2 ≤ r) (har : r + 2 ≤ a) (hs : 2 ≤ s) (hbs : s + 2 ≤ b) :
    (r - 2) + (a - r - 2) + (s - 2) + (b - s - 2) + 8 = a + b := by
  omega
