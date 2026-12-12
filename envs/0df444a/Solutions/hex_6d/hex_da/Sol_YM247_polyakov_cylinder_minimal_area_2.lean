-- Prove2me | solution 2 for YM247.polyakov_cylinder_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:24:27.090859+00:00
-- url     : https://prove2.me/submissions/d7ac782c-7aef-4655-afdd-626ee56a29e4

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (L R Lt : Nat) (hR : 2 * R ≤ L) :
    R * Lt ≤ (L - R) * Lt := by
  have h1 : R ≤ L - R := by omega
  exact Nat.mul_le_mul_right Lt h1
