-- Prove2me | solution 1 for WeilConjectures.Etale.isScalarTower_adjoinRootUniformizerMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:04.704824+00:00
-- url     : https://prove2.me/submissions/481c562d-485f-4e7d-ad47-88d27e9536cc

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isScalarTower_adjoinRootUniformizerMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

/-- $A\to A_1\to B'$ is a scalar tower -/
theorem _root_.solution :
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A _ a = adjoinRootUniformizerMap π πB e w hw (algebraMap A _ a)
    simp [adjoinRootUniformizerMap, AdjoinRoot.algebraMap_eq]

end WeilConjectures.Etale

end
