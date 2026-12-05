-- Prove2me | solution 1 for WeilConjectures.Etale.formallyUnramified_baseChange_adjoinRoot_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:08.709177+00:00
-- url     : https://prove2.me/submissions/417cf4ba-5169-4fee-ac19-7c1dfcd1c5c8

import Mathlib
import Theorems.hex_98.hex_07.Thm_WeilConjectures_Etale_formallyUnramified_of_forall_isMaximal
import Theorems.hex_82.hex_34.Thm_WeilConjectures_Etale_isUnramifiedAt_adjoinRoot_uniformizer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formallyUnramified_baseChange_adjoinRoot_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct KaehlerDifferential

namespace WeilConjectures.Etale

/-- $B'$ is formally unramified over $A_1$, and so are its base changes -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (A₂ : Type*) [CommRing A₂] [Algebra (AdjoinRoot (X ^ e - C π)) A₂] :
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Algebra.FormallyUnramified (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) ∧
      Algebra.FormallyUnramified A₂ (A₂ ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) := by
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have h : Algebra.FormallyUnramified (AdjoinRoot (X ^ e - C π))
      (AdjoinRoot (X ^ e - C (w : B))) :=
    formallyUnramified_of_forall_isMaximal fun m _ =>
      isUnramifiedAt_adjoinRoot_uniformizer π πB hπB e he w hw hsepAB m
  exact ⟨h, inferInstance⟩

end WeilConjectures.Etale

end
