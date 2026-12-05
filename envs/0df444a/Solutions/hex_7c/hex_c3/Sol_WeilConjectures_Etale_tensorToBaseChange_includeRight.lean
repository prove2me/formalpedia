-- Prove2me | solution 1 for WeilConjectures.Etale.tensorToBaseChange_includeRight
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:46.306121+00:00
-- url     : https://prove2.me/submissions/3a1d3852-5b78-43cd-8a26-e383c18f9e72

import Mathlib
import Theorems.hex_1e.hex_d9.Thm_WeilConjectures_Etale_tensorToBaseChange_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tensorToBaseChange_includeRight`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))

/-- `tensorToBaseChange` on $O_1$ -/
theorem _root_.solution (o : O₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    tensorToBaseChange π πB e d w hw (Algebra.TensorProduct.includeRight (R := A) (A := B) o) =
      o ⊗ₜ[A₁] (1 : B') := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  rw [Algebra.TensorProduct.includeRight_apply, tensorToBaseChange_tmul, map_one]

end WeilConjectures.Etale

end
