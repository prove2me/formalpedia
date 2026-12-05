-- Prove2me | solution 1 for WeilConjectures.Etale.tensor_finite_etale_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:50.573476+00:00
-- url     : https://prove2.me/submissions/eaad1366-dc50-41fa-88f3-efbb9fef887b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tensor_finite_etale_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.Etale

/-- Base change of a finite étale algebra over a localization -/
theorem _root_.solution (H B₂ BF E : Type) [CommRing H] [CommRing B₂]
    [CommRing BF] [CommRing E] [Algebra H B₂] [Algebra H BF] [Algebra BF E] [Algebra H E]
    [IsScalarTower H BF E] [Module.Finite BF E] [Algebra.Etale BF E] (S : Submonoid H)
    [IsLocalization S BF] :
    ∃ (_ : Algebra (B₂ ⊗[H] BF) (B₂ ⊗[H] E)) (_ : IsScalarTower B₂ (B₂ ⊗[H] BF) (B₂ ⊗[H] E)),
      Module.Finite (B₂ ⊗[H] BF) (B₂ ⊗[H] E) ∧ Algebra.Etale (B₂ ⊗[H] BF) (B₂ ⊗[H] E) ∧
      IsLocalization (Algebra.algebraMapSubmonoid B₂ S) (B₂ ⊗[H] BF) := by
  let BF' := B₂ ⊗[H] BF
  let Y := B₂ ⊗[H] E
  let φ : BF' →ₐ[B₂] Y := Algebra.TensorProduct.map (AlgHom.id B₂ B₂) (IsScalarTower.toAlgHom H BF E)
  letI : Algebra BF' Y := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B₂ BF' Y := IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  letI : Algebra BF BF' := Algebra.TensorProduct.rightAlgebra
  letI : Algebra E Y := Algebra.TensorProduct.rightAlgebra
  letI : Algebra BF Y := ((algebraMap BF' Y).comp (algebraMap BF BF')).toAlgebra
  haveI : IsScalarTower BF BF' Y := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower H BF BF' := IsScalarTower.of_algebraMap_eq fun h ↦ by
    change algebraMap H B₂ h ⊗ₜ[H] (1 : BF) = (1 : B₂) ⊗ₜ[H] algebraMap H BF h
    rw [Algebra.algebraMap_eq_smul_one (A := B₂), Algebra.algebraMap_eq_smul_one (A := BF),
      TensorProduct.smul_tmul]
  haveI : IsScalarTower H E Y := IsScalarTower.of_algebraMap_eq fun h ↦ by
    change algebraMap H B₂ h ⊗ₜ[H] (1 : E) = (1 : B₂) ⊗ₜ[H] algebraMap H E h
    rw [Algebra.algebraMap_eq_smul_one (A := B₂), Algebra.algebraMap_eq_smul_one (A := E),
      TensorProduct.smul_tmul]
  haveI : IsScalarTower BF E Y := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change φ ((1 : B₂) ⊗ₜ[H] x) = (1 : B₂) ⊗ₜ[H] algebraMap BF E x
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  haveI : IsScalarTower H BF' Y := IsScalarTower.of_algebraMap_eq fun h ↦ by
    rw [IsScalarTower.algebraMap_apply H BF BF', ← IsScalarTower.algebraMap_apply BF BF' Y,
      IsScalarTower.algebraMap_apply BF E Y, ← IsScalarTower.algebraMap_apply H BF E,
      IsScalarTower.algebraMap_apply H E Y]
  haveI : IsScalarTower H B₂ Y := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower H B₂ BF' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower H BF Y := IsScalarTower.of_algebraMap_eq fun h ↦ by
    rw [IsScalarTower.algebraMap_apply H BF' Y, IsScalarTower.algebraMap_apply H BF BF']
    rfl

  haveI P1 : Algebra.IsPushout H B₂ BF BF' := TensorProduct.isPushout
  have P2 : Algebra.IsPushout H B₂ E Y := TensorProduct.isPushout
  have P3 : Algebra.IsPushout BF BF' E Y :=
    ((Algebra.IsPushout.comp_iff (R := H) (S := BF) (R' := B₂) (S' := BF') (T := E)
      (T' := Y)).mp P2.symm).symm
  haveI := P3
  let e : BF' ⊗[BF] E ≃ₐ[BF'] Y := Algebra.IsPushout.equiv BF BF' E Y
  haveI : Algebra.Etale BF' (BF' ⊗[BF] E) := Algebra.Etale.baseChange (R := BF) (A := E) (B := BF')
  refine ⟨inferInstance, inferInstance, Module.Finite.equiv e.toLinearEquiv,
    Algebra.Etale.of_equiv e, ?_⟩
  exact (Algebra.isLocalization_iff_isPushout S BF).mpr P1

end WeilConjectures.Etale
end

end
