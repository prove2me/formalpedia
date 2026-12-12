-- Prove2me | solution 1 for OV99.n6_mub_perm_to_hook_25_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:59:28.948677+00:00
-- url     : https://prove2.me/submissions/606491f7-4433-4feb-b6f7-a3a673dfee89

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (P S : Int) :
    5 * S ≤ 18 * P ↔ 5 * (S - P) ≤ 13 * P := by
  constructor <;> intro h <;> omega
