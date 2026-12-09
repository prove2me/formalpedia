-- Prove2me | solution 1 for DistanceLaplacianCore.wheel_odd_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:59:30.427804+00:00
-- url     : https://prove2.me/submissions/44b48ba8-3600-4de3-9a35-eea07f73cc24

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) + 2 + 1 = (2 * k + 1) + 1 := by
  omega
