-- Prove2me | solution 1 for BornRigidity.d3_simplex_tail_all_k_ge_14
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:36:38.545253+00:00
-- url     : https://prove2.me/submissions/f1516603-41c5-4763-8e31-ee950842557c

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (k : Nat) (hk : k >= 14) :
    97 * 32 * (k + 1) > 180 * 243 := by
  omega
