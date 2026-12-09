-- Prove2me | solution 1 for ThresholdTwinSNFCore.adj_dim_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:39:42.273475+00:00
-- url     : https://prove2.me/submissions/3f0aaaac-efc9-4a4b-82e6-9271c2973a19

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (A B r : Nat) (h : r ≤ A) :
    B + r + (A - r) = A + B := by omega
