-- Prove2me | solution 1 for WeilConjectures.Etale.polynomialLine_succIso_over
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:56.969189+00:00
-- url     : https://prove2.me/submissions/c1146647-0a57-4a7d-9ec5-acc5085f4a4b

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.polynomialLine_succIso_over`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Compatibility of the two presentations of the affine line over $R$ -/
theorem _root_.solution (R : Type) [CommRing R] :
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso R 0).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) = P1.ιU R ≫ P1.π R := by
  rw [P1.ιU_π]
  change (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.finSuccEquiv R 0).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  have h1 : (MvPolynomial.finSuccEquiv R 0).toRingHom (algebraMap R (MvPolynomial (Fin 1) R) r) =
      Polynomial.C (MvPolynomial.C r) := (MvPolynomial.finSuccEquiv R 0).commutes r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, h1, Polynomial.coe_mapRingHom,
    Polynomial.map_C]
  simp [MvPolynomial.isEmptyRingEquiv]
  exact MvPolynomial.coeff_zero_C r

end WeilConjectures.Etale
end

end
