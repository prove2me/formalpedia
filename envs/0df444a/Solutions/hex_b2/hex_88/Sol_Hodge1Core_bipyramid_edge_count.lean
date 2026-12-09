-- Prove2me | solution 1 for Hodge1Core.bipyramid_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:22:48.371347+00:00
-- url     : https://prove2.me/submissions/9b46311a-75f9-4f5a-849f-120521ddce6e

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) (hn : 3 ≤ n) :
    n + n + (n - 2) + 2 = 3 * n := by
  omega
