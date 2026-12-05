-- Prove2me | solution 1 for WeilConjectures.Etale.algebraMap_baseChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:55.585177+00:00
-- url     : https://prove2.me/submissions/85b762dd-534b-4c3d-bb49-dd1b8f0bf372

import Mathlib
import Theorems.hex_af.hex_fc.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootPowMap
import Theorems.hex_a9.hex_e1.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootUniformizerMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.algebraMap_baseChange_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

/-- The structure map $A\to S$ -/
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    ∀ a : A, algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
        AdjoinRoot (X ^ e - C (w : B))) a =
      (1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ
        algebraMap B (AdjoinRoot (X ^ e - C (w : B))) (algebraMap A B a) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have h1 := isScalarTower_adjoinRootPowMap π e d
  have h2 := isScalarTower_adjoinRootUniformizerMap π πB e w hw
  intro a
  rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply A
    (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)),
    Algebra.algebraMap_eq_smul_one (algebraMap A (AdjoinRoot (X ^ e - C π)) a),
    TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
    ← IsScalarTower.algebraMap_apply A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B)))]
  rfl

end WeilConjectures.Etale

end
