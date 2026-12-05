-- Prove2me | solution 1 for WeilConjectures.Etale.genericInv_compat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:58.804532+00:00
-- url     : https://prove2.me/submissions/bdee4fca-8f22-4f8f-adc4-16a8b30a0926

import Mathlib
import Definitions.hex_ef.hex_7f.Def_WeilConjectures_Etale_BijectiveGenericFwdDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericInv_compat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "R₁" => B ⊗[A] O₁

private lemma root_pow_eq'' {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    AdjoinRoot.root (X ^ n - C c) ^ n = AdjoinRoot.of _ c := by
  have := AdjoinRoot.eval₂_root (X ^ n - C c)
  simpa [sub_eq_zero] using this

private lemma pow_mul_inv_unit {T : Type*} [CommRing T] (n : ℕ) (Y G P : T) (hP : IsUnit P)
    (h : Y ^ n = G * P ^ n) : (Y * ((hP.unit⁻¹ : Tˣ) : T)) ^ n = G := by
  have hu : P * ((hP.unit⁻¹ : Tˣ) : T) = 1 := by
    have := hP.unit.mul_inv
    rwa [hP.unit_spec] at this
  rw [mul_pow, h, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

private lemma genericInvB'_of (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) (b : B) :
    genericInvB' π πB e d w hw hπB (AdjoinRoot.of _ b) =
      algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) (algebraMap B R₁ b) := by
  simp only [genericInvB', AdjoinRoot.lift_of, RingHom.comp_apply]

private lemma unif_of (a : A) :
    adjoinRootUniformizerMap π πB e w hw (AdjoinRoot.of _ a) =
      AdjoinRoot.of (X ^ e - C (w : B)) (algebraMap A B a) := by
  simp only [adjoinRootUniformizerMap, AdjoinRoot.lift_of]
  rfl

private lemma pow_of (a : A) :
    adjoinRootPowMap π e d (AdjoinRoot.of _ a) = AdjoinRoot.of (X ^ (e * d) - C π) a := by
  simp only [adjoinRootPowMap, AdjoinRoot.lift_of]
  rfl

private lemma alg_AB (a : A) : algebraMap B R₁ (algebraMap A B a) = algebraMap A R₁ a :=
  (IsScalarTower.algebraMap_apply A B R₁ a).symm

/-- The two maps to $R_1[1/\pi]$ agree on $A_1$ -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    (genericInvO₁ π e d).comp (adjoinRootPowMap π e d) =
      (genericInvB' π πB e d w hw hπB).comp (adjoinRootUniformizerMap π πB e w hw) := by
  set T := Localization.Away (algebraMap A R₁ π)
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    rw [pow_of]
    rw [unif_of]
    rw [genericInvB'_of]
    rw [alg_AB]
    simp only [genericInvO₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    exact Algebra.TensorProduct.includeRight.commutes a
  · simp only [RingHom.comp_apply, genericInvO₁, genericInvB', adjoinRootPowMap,
      adjoinRootUniformizerMap, AdjoinRoot.lift_root, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_mul, AdjoinRoot.lift_of, map_pow]
    have hu : algebraMap R₁ T (algebraMap B R₁ πB) * ((hπB.unit⁻¹ : Tˣ) : T) = 1 := by
      have := hπB.unit.mul_inv
      rwa [hπB.unit_spec] at this
    rw [mul_left_comm, hu, mul_one]

end WeilConjectures.Etale

end
