-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.chebS_at_minus_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:23:12.79247+00:00
-- url     : https://prove2.me/submissions/ec9598a1-b3a1-4f17-a1f0-4d87d74da731

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900
import Theorems.hex_59.hex_bf.Thm_F128ChebyshevPrismCoronaCore_chebS_at_minus_two_pair

open F128ChebyshevPrismCoronaCore

theorem solution (k : Nat) :
    chebS (-2) k = if k % 2 = 0 then (k : Int) + 1 else -((k : Int) + 1) :=
  (chebS_at_minus_two_pair k).1
