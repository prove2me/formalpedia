-- Prove2me | solution 2 for Airr_9CEV3D.johnson_cluster_disjoint_element_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:56:22.984234+00:00
-- url     : https://prove2.me/submissions/162bafc7-de96-479a-a4e7-2ee591827c0e

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    n - k - 1 ≥ k - 1 := by
  omega
