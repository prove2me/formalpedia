-- Prove2me | solution 1 for WeilConjectures.Etale.relativePolynomialZeroIso_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:07.182398+00:00
-- url     : https://prove2.me/submissions/36665221-57e1-4fd0-a08a-ae62c2b42010

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativePolynomialZeroIso_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialZeroIso)

namespace WeilConjectures.Etale

/-- The identification of the polynomial ring in zero variables is compatible with base change -/
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    IsPullback (Spec.map (CommRingCat.ofHom φ))
      (relativePolynomialZeroIso A').hom (relativePolynomialZeroIso A).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 0) φ))) := by
  refine IsPullback.of_vert_isIso ⟨?_⟩
  change Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyRingEquiv A (Fin 0)).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyRingEquiv A' (Fin 0)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 0) φ))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  all_goals
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.isEmptyRingEquiv]
    · intro i
      exact i.elim0

end WeilConjectures.Etale
end

end
