-- Prove2me | solution 1 for ThresholdTwinSNFCore.split_dist_dim_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:42:40.446079+00:00
-- url     : https://prove2.me/submissions/c0b51d1b-3719-4a4d-9175-6c9e917b77db

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (a b : Nat) (ha : 2 ≤ a) :
    (b + 1) + (a - 2) + 1 = a + b := by omega
