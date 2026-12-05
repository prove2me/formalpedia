-- Prove2me | solution 1 for WeilConjectures.Etale.linearSubstIso_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:11.557916+00:00
-- url     : https://prove2.me/submissions/74245ece-075c-448f-af73-f9a908bb6869

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.linearSubstIso_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- The linear substitution of the identity matrix is the identity -/
theorem _root_.solution (R : Type) [CommRing R] (d : ℕ) :
    linearSubstIso R d 1 = Iso.refl _ := by
  ext1
  change Spec.map (CommRingCat.ofHom (linearSubst R d ((1 : Matrix.GeneralLinearGroup (Fin d) R) :
    Matrix (Fin d) (Fin d) R)).toRingHom) = 𝟙 _
  rw [Matrix.GeneralLinearGroup.coe_one, linearSubst_one]
  exact Spec.map_id _

end WeilConjectures.Etale
end

end
