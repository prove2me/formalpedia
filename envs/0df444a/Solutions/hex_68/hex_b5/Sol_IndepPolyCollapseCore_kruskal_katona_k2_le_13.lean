-- Prove2me | solution 1 for IndepPolyCollapseCore.kruskal_katona_k2_le_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:11:01.698014+00:00
-- url     : https://prove2.me/submissions/2d0a81f2-7524-4af6-ab3e-2a5984a3bce7

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : m ≤ 13) : kk23 m ≤ m := by
  revert m hm
  decide
