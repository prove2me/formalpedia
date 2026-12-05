-- Prove2me | solution 1 for WeilConjectures.Etale.linearSubstIso_hom_comp_structure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:08.990979+00:00
-- url     : https://prove2.me/submissions/3fe0aac8-7302-496f-b397-383c23f785ab

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.linearSubstIso_hom_comp_structure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Linear substitutions are automorphisms of affine space over the base -/
theorem _root_.solution (R : Type) [CommRing R] (d : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin d) R) :
    (linearSubstIso R d M).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun r ↦ (linearSubst R d (M : Matrix (Fin d) (Fin d) R)).commutes r)

end WeilConjectures.Etale
end

end
