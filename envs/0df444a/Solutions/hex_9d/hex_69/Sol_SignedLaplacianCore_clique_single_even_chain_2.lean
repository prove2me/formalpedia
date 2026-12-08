-- Prove2me | solution 1 for SignedLaplacianCore.clique_single_even_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:01:20.753835+00:00
-- url     : https://prove2.me/submissions/03d882d1-2124-45db-b1f4-1fc876780b2e

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (k : Nat) :
    (2 * k) ∣ ((2 * k - 2) * (2 * k)) :=
  Nat.dvd_mul_left (2 * k) (2 * k - 2)
