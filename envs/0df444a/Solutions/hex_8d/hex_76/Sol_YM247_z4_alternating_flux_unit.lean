-- Prove2me | solution 1 for YM247.z4_alternating_flux_unit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:22:47.613147+00:00
-- url     : https://prove2.me/submissions/b44cb1f1-e66e-47b9-a924-c2f0d3f21a3a

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (x : Vec4) :
    (z4PlaqFlux 0 1 x) * (z4PlaqFlux 0 1 x) = 1 ∧
    (z4PlaqFlux 0 2 x) * (z4PlaqFlux 0 2 x) = 1 ∧
    (z4PlaqFlux 0 3 x) * (z4PlaqFlux 0 3 x) = 1 ∧
    (z4PlaqFlux 1 2 x) * (z4PlaqFlux 1 2 x) = 1 ∧
    (z4PlaqFlux 1 3 x) * (z4PlaqFlux 1 3 x) = 1 ∧
    (z4PlaqFlux 2 3 x) * (z4PlaqFlux 2 3 x) = 1 := by
  have key : ∀ t : Int, (t = 1 ∨ t = -1) → t * t = 1 := by
    rintro t (rfl | rfl) <;> decide
  obtain ⟨a, b, c, d⟩ := x
  simp only [z4PlaqFlux, z4AltPot, z4Shift]
  exact ⟨key _ (by omega), key _ (by omega), key _ (by omega), key _ (by omega), key _ (by omega), key _ (by omega)⟩
