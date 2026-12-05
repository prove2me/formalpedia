-- Prove2me | solution 1 for WeilConjectures.Etale.torsorPoint_act
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:23.797155+00:00
-- url     : https://prove2.me/submissions/eccbeb9a-3a00-421b-9c8f-2352ef620281

import Mathlib
import Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.torsorPoint_act`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

/-- `torsorPoint` and the action -/
theorem _root_.solution (P : FEtTorsor (Spec (.of S)) M) [IsAffine P.E] {Ω : Type} [CommRing Ω]
    (φ : Γ(P.E, ⊤) →+* Ω) (m : M) :
    torsorPoint P φ ≫ P.act m = torsorPoint P (φ.comp (P.act m).appTop.hom) := by
  rw [torsorPoint, torsorPoint, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
    ← Spec.map_comp]
  rfl

end WeilConjectures.Etale
end

end
