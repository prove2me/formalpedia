-- Prove2me | solution 1 for YM247.d4_orbit_grid_and_antipodal_parity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:33.31241+00:00
-- url     : https://prove2.me/submissions/529f2e97-4ab5-4e69-885e-8fea0ed599e1

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (m j : Nat) :
    let L := 2 * m
    let V := 8 * L^4
    let E := 12 * V
    let P := 32 * V
    32 * ((2 * L)^3 * L) = P ∧
    8 * E = 3 * P ∧
    (2 * j + 1 + L) % 2 = 1 := by
  intro L V E P
  exact ⟨by grind, by grind, by omega⟩
