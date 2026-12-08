-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.chebS_at_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:22:39.358749+00:00
-- url     : https://prove2.me/submissions/8985c008-57f1-4e15-bc76-6ab37c42515e

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900
import Theorems.hex_d4.hex_f2.Thm_F128ChebyshevPrismCoronaCore_chebS_at_two_pair

open F128ChebyshevPrismCoronaCore

theorem solution (k : Nat) : chebS 2 k = (k : Int) + 1 :=
  (chebS_at_two_pair k).1
