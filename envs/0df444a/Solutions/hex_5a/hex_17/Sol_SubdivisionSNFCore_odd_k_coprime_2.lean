-- Prove2me | solution 1 for SubdivisionSNFCore.odd_k_coprime_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:17:05.538653+00:00
-- url     : https://prove2.me/submissions/bad830ee-0c9f-4b75-a78c-7e38f77cb87b

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (t : Nat) :
    ((2 * t + 1 : Int) % 2) = 1 := by
  omega
