-- Prove2me | solution 1 for WeilConjectures.Etale.generic_flat_normal_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:44:00.555047+00:00
-- url     : https://prove2.me/submissions/3f833507-3304-4eef-aec6-73842a29d526

import Mathlib
import Theorems.hex_96.hex_2a.Thm_WeilConjectures_Etale_bijective_genericFwd
import Theorems.hex_42.hex_39.Thm_WeilConjectures_Etale_flat_and_normal_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generic_flat_normal_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

/-- The generic comparison, flatness and normality of $S$ -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
    [IsDomain A] [IsDiscreteValuationRing A] [IsLocalRing A]
    [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType A B]
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (π : A) (hπ : Irreducible π) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (hπB0 : πB ≠ 0) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (heB : IsUnit (e : B)) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e)
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField) :
    Function.Bijective (genericFwd π πB e d w hw) ∧
    (letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Module.Flat (AdjoinRoot (X ^ (e * d) - C π))
        (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B))) ∧
      ∀ (Q : Ideal (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B)))) [Q.IsMaximal],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) :=
  ⟨bijective_genericFwd π πB e d w hw he.ne',
    flat_and_normal_baseChange π πB hπB e d he hd w hw hπ hπB0 heB hsepAB⟩

end WeilConjectures.Etale

end
