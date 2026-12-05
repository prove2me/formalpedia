-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineSpaceTop_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:43:46.025153+00:00
-- url     : https://prove2.me/submissions/8ef2b515-bc37-45a6-9b3e-9ddb68073b14

import Mathlib
import Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineSpaceTop_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top trace of affine $0$-space is the transported point trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A)))))
    (hC : LocallyProjective K C.p)
    (h : ((relativePolynomialZeroIso A).hom ≫ C.j) ≫ C.p = 𝟙 _) :
    (@id (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A))) ⋙ RfShriek.higher C.j C.p 0 ≅
        CurveTr.Dsh ℓ (Spec (.of A))) (relativeAffineSpaceTop ℓ hℓ A 0 C hC)) =
      (higherShriekConstSourceIso ℓ (relativePolynomialZeroIso A) C.j C.p 0).symm ≪≫
        relativeAffineTopPoint ℓ ((relativePolynomialZeroIso A).hom ≫ C.j) C.p h := by
  rfl

end WeilConjectures.Etale
end

end
