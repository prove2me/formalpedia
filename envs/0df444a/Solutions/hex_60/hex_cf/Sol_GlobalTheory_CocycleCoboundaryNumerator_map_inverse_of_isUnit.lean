-- Prove2me | solution 1 for GlobalTheory.CocycleCoboundaryNumerator.map_inverse_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:08:54.929904+00:00
-- url     : https://prove2.me/submissions/ead8a53e-25cd-48a1-a6be-1a5690bd164c

import Mathlib
set_option autoImplicit false
theorem solution {E E' : Type} [CommRing E] [CommRing E'] (θ : E →+* E') {x : E}
    (hx : IsUnit x) : Ring.inverse (θ x) = θ (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  have : θ (u : E) = ((Units.map (θ : E →* E') u : E'ˣ) : E') := rfl
  rw [this, Ring.inverse_unit, Ring.inverse_unit]
  simp
