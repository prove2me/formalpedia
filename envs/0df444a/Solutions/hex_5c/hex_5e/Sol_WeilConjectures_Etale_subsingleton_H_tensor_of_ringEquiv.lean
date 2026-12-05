-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H_tensor_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:21.834072+00:00
-- url     : https://prove2.me/submissions/62a28ff1-51ca-4baf-9b1f-677ef7c3c107

import Mathlib
import Theorems.hex_f4.hex_1b.Thm_WeilConjectures_Etale_subsingleton_H_of_ringRetract
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H_tensor_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Vanishing transported along an isomorphism of algebras -/
theorem _root_.solution {S H H' K : Type} [CommRing S] [CommRing H]
    [CommRing H'] [CommRing K] [Algebra S H] [Algebra S H'] [Algebra S K] (r : H ≃+* H')
    (hr : ∀ s, r (algebraMap S H s) = algebraMap S H' s) (Λ : Ab.{1}) (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (.of (H' ⊗[S] K)))
      (const (Spec (.of (H' ⊗[S] K))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of (H ⊗[S] K)))
      (const (Spec (.of (H ⊗[S] K))) Λ) v) := by
  let rA : H ≃ₐ[S] H' := AlgEquiv.ofRingEquiv (f := r) hr
  let cg := Algebra.TensorProduct.congr rA (AlgEquiv.refl : K ≃ₐ[S] K)
  exact subsingleton_H_of_ringRetract cg.toRingHom cg.symm.toRingHom
    (fun x ↦ cg.symm_apply_apply x) Λ v h

end WeilConjectures.Etale
end

end
