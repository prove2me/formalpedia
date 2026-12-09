-- Prove2me | solution 1 for ThresholdTwinSNFCore.split_dist_dim_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:42:56.86432+00:00
-- url     : https://prove2.me/submissions/65d3b50b-829b-4436-87c6-bdbfd5d84f90

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (a b : Nat) (ha : 2 ≤ a) :
    b + (a - 1) + 1 = a + b := by omega
