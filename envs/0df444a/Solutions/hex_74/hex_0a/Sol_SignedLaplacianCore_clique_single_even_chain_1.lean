-- Prove2me | solution 1 for SignedLaplacianCore.clique_single_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:01:03.539366+00:00
-- url     : https://prove2.me/submissions/6ea237ce-6dad-4223-b7c5-aec5c6697a57

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (k : Nat) :
    2 ∣ (2 * k) :=
  Nat.dvd_mul_right 2 k
