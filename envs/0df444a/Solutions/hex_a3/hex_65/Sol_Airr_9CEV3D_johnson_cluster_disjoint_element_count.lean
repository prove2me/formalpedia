-- Prove2me | solution 1 for Airr_9CEV3D.johnson_cluster_disjoint_element_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:54:06.703875+00:00
-- url     : https://prove2.me/submissions/1589478b-e8b4-4eca-8bb9-591445846799

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    n - k - 1 ≥ k - 1 := by omega
