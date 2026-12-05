-- Prove2me | solution 1 for WeilConjectures.Etale.tensorToBaseChange_rootPow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:56.654961+00:00
-- url     : https://prove2.me/submissions/58855e99-2a00-401a-b238-ac904ac2b434

import Mathlib
import Theorems.hex_30.hex_1a.Thm_WeilConjectures_Etale_pow_tmul_one_eq
import Theorems.hex_7c.hex_c3.Thm_WeilConjectures_Etale_tensorToBaseChange_includeRight

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tensorToBaseChange_rootPow`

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

/-- `tensorToBaseChange` on $y^d$ -/
theorem _root_.solution :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    tensorToBaseChange π πB e d w hw (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (AdjoinRoot.root (X ^ (e * d) - C π) ^ d)) =
      ((1 : O₁) ⊗ₜ[A₁] AdjoinRoot.of (X ^ e - C (w : B)) πB) *
        ((1 : O₁) ⊗ₜ[A₁] AdjoinRoot.root (X ^ e - C (w : B))) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  rw [tensorToBaseChange_includeRight, pow_tmul_one_eq, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]

end WeilConjectures.Etale

end
