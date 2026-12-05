-- Prove2me | solution 1 for WeilConjectures.Etale.genericInvS_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:40:41.596524+00:00
-- url     : https://prove2.me/submissions/1c65d5a5-54f4-4bbf-a6a9-04c8ebbf9b31

import Mathlib
import Theorems.hex_2a.hex_fa.Thm_WeilConjectures_Etale_genericInvS_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericInvS_algebraMap`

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
local notation "R₁" => B ⊗[A] O₁

/-- `genericInvS` sends $\pi$ to $\pi$ -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericInvS π πB e d w hw hπB (algebraMap A (O₁ ⊗[A₁] B') π) =
      algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) (algebraMap A R₁ π) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have h1 : algebraMap A (O₁ ⊗[A₁] B') π = (algebraMap A O₁ π) ⊗ₜ[A₁] (1 : B') :=
    Algebra.TensorProduct.algebraMap_apply _
  refine (congrArg (genericInvS π πB e d w hw hπB) h1).trans ?_
  refine (genericInvS_tmul π πB e d w hw hπB _ _).trans ?_
  rw [map_one, mul_one]
  simp only [genericInvO₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  exact Algebra.TensorProduct.includeRight.commutes π

end WeilConjectures.Etale

end
