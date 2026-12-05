-- Prove2me | solution 1 for WeilConjectures.Etale.isIntegral_baseChange_adjoinRoot_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:17.802635+00:00
-- url     : https://prove2.me/submissions/1bbc9fde-3016-4ed6-a851-619989768569

import Mathlib
import Theorems.hex_05.hex_63.Thm_WeilConjectures_Etale_isIntegral_adjoinRootPowMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIntegral_baseChange_adjoinRoot_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- $S$ is integral over $B$ -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    ∀ z : AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B)),
      letI := ((Algebra.TensorProduct.includeRight (R := AdjoinRoot (X ^ e - C π))
        (A := AdjoinRoot (X ^ (e * d) - C π)) (B := AdjoinRoot (X ^ e - C (w : B)))).toRingHom.comp
        (algebraMap B (AdjoinRoot (X ^ e - C (w : B))))).toAlgebra
      IsIntegral B z := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  intro z
  let A₁ := AdjoinRoot (X ^ e - C π)
  let O₁ := AdjoinRoot (X ^ (e * d) - C π)
  let B' := AdjoinRoot (X ^ e - C (w : B))
  have : Algebra.IsIntegral A₁ O₁ := isIntegral_adjoinRootPowMap π e d hd
  have hB'fin : Module.Finite B B' := (monic_X_pow_sub_C (w : B) he.ne').finite_adjoinRoot
  have : Algebra.IsIntegral B B' := Algebra.IsIntegral.of_finite B B'

  let _ : Algebra B' (O₁ ⊗[A₁] B') :=
    (Algebra.TensorProduct.includeRight (R := A₁) (A := O₁) (B := B')).toRingHom.toAlgebra
  have hz' : IsIntegral B' z := by
    have h0 : IsIntegral B' (Algebra.TensorProduct.comm A₁ O₁ B' z) :=
      Algebra.IsIntegral.isIntegral _
    have hcomp : (algebraMap B' (O₁ ⊗[A₁] B')).comp (RingHom.id B') =
        (Algebra.TensorProduct.comm A₁ B' O₁).toRingHom.comp (algebraMap B' (B' ⊗[A₁] O₁)) :=
      RingHom.ext fun b => by
        show (1 : O₁) ⊗ₜ b = Algebra.TensorProduct.comm A₁ B' O₁ (b ⊗ₜ 1)
        rw [Algebra.TensorProduct.comm_tmul]
    have h1 := h0.map_of_comp_eq (RingHom.id B') (Algebra.TensorProduct.comm A₁ B' O₁).toRingHom hcomp
    have h2 : (Algebra.TensorProduct.comm A₁ B' O₁).toRingHom (Algebra.TensorProduct.comm A₁ O₁ B' z)
        = z := by
      show Algebra.TensorProduct.comm A₁ B' O₁ (Algebra.TensorProduct.comm A₁ O₁ B' z) = z
      rw [← Algebra.TensorProduct.comm_symm]; exact AlgEquiv.symm_apply_apply _ _
    rwa [h2] at h1
  let _ : Algebra B (O₁ ⊗[A₁] B') :=
    ((Algebra.TensorProduct.includeRight (R := A₁) (A := O₁) (B := B')).toRingHom.comp
      (algebraMap B B')).toAlgebra
  have : IsScalarTower B B' (O₁ ⊗[A₁] B') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (R := B) (A := B') z hz'

end WeilConjectures.Etale

end
