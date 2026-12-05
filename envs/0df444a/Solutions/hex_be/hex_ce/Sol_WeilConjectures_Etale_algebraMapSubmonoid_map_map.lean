-- Prove2me | solution 1 for WeilConjectures.Etale.algebraMapSubmonoid_map_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:43.799874+00:00
-- url     : https://prove2.me/submissions/034d48ce-d63e-4cab-8301-eaed28a63ce2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.algebraMapSubmonoid_map_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.Etale

/-- Images of a submonoid under composed maps -/
theorem _root_.solution {A H B₂ C : Type} [CommRing A] [CommRing H] [CommRing B₂]
    [CommRing C] [Algebra H B₂] [Algebra B₂ C] (g : A →+* H) (φ : A →+* B₂)
    (hφ : ∀ a, algebraMap H B₂ (g a) = φ a) (p : Submonoid A) :
    Algebra.algebraMapSubmonoid C ((p.map g).map (algebraMap H B₂)) =
      p.map ((algebraMap B₂ C).comp φ) := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp [hφ]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, by simp [hφ]⟩

end WeilConjectures.Etale
end

end
