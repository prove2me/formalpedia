-- Prove2me | solution 1 for ThresholdTwinSNFCore.adj_dim_partition_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:39:58.992693+00:00
-- url     : https://prove2.me/submissions/7d15570b-0b4e-4cec-b6a7-c449e0ea6be3

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (A B r : Nat) (hr : 1 ≤ r) (hA : r - 1 ≤ A) (hB : 1 ≤ B) :
    (B - 1) + r + (A - (r - 1)) = A + B := by omega
