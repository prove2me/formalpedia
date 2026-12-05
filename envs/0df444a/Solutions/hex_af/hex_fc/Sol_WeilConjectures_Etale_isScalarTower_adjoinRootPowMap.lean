-- Prove2me | solution 1 for WeilConjectures.Etale.isScalarTower_adjoinRootPowMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:00.877158+00:00
-- url     : https://prove2.me/submissions/24893865-c888-4a3b-a164-20a50b3c372c

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isScalarTower_adjoinRootPowMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*}
  [CommRing A]
  [CommRing B]
  [Algebra A B]
  (π : A)
  (e d : ℕ)

/-- $A\to A_1\to O_1$ is a scalar tower -/
theorem _root_.solution :
    letI := (adjoinRootPowMap π e d).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) := by
  letI := (adjoinRootPowMap π e d).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A _ a = adjoinRootPowMap π e d (algebraMap A _ a)
    simp [adjoinRootPowMap, AdjoinRoot.algebraMap_eq]

end WeilConjectures.Etale

end
