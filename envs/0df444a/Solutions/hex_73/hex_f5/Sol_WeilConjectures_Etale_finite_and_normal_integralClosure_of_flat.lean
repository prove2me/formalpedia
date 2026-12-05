-- Prove2me | solution 1 for WeilConjectures.Etale.finite_and_normal_integralClosure_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:11.902564+00:00
-- url     : https://prove2.me/submissions/11157dd2-d6f5-4bf2-8f08-c8377ee6e678

import Mathlib
import Theorems.hex_29.hex_11.Thm_WeilConjectures_Etale_finite_and_normal_integralClosure_of_etale
import Theorems.hex_6b.hex_50.Thm_WeilConjectures_Etale_mem_span_of_isIntegral_mul_eq
import Theorems.hex_30.hex_c4.Thm_WeilConjectures_Etale_normal_of_ringEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_and_normal_integralClosure_of_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- The integral closure of a flat normal algebra with étale generic fibre -/
theorem _root_.solution
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {D : Type*} [CommRing D] [Algebra R D] [Module.Flat R D]
    (hnorm : ∀ (Q : Ideal D) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (F : Type*) [CommRing F] [Algebra D F] [Algebra K F] [Algebra R F] [IsScalarTower R D F]
    [IsScalarTower R K F] [IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors R)) F]
    [Algebra.Etale K F] :
    Module.Finite R (integralClosure R D) ∧
      ∀ (Q : Ideal (integralClosure R D)) [Q.IsPrime],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  obtain ⟨hfin, hnormF⟩ := finite_and_normal_integralClosure_of_etale (R := R) K (F := F)

  have hreg : Algebra.algebraMapSubmonoid D (nonZeroDivisors R) ≤ nonZeroDivisors D := by
    rintro _ ⟨r, hr, rfl⟩
    have hsr : IsSMulRegular D r :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero hr))
    refine mem_nonZeroDivisors_iff_right.2 fun d hd => hsr ?_
    simp only [smul_zero, Algebra.smul_def]
    rw [mul_comm] at hd
    rw [hd, mul_zero]
  have hinj : Function.Injective (algebraMap D F) := IsLocalization.injective F hreg

  have hsurj : ∀ x : F, IsIntegral R x → ∃ d : D, algebraMap D F d = x := by
    intro x hx
    obtain ⟨⟨d, ⟨_, r, hr, rfl⟩⟩, hxd⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid D (nonZeroDivisors R)) x
    have hmul : x * algebraMap R F r = algebraMap D F d := by
      rw [IsScalarTower.algebraMap_apply R D F]; exact hxd
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1
      (mem_span_of_isIntegral_mul_eq hnorm r d (nonZeroDivisors R) le_rfl x hmul hx)
    refine ⟨t, ?_⟩
    have hu : IsUnit (algebraMap R F r) := by
      rw [IsScalarTower.algebraMap_apply R D F]
      exact IsLocalization.map_units F (⟨_, r, hr, rfl⟩ : Algebra.algebraMapSubmonoid D _)
    refine hu.mul_left_injective ?_
    simp only
    rw [hmul, ← ht, map_mul, ← IsScalarTower.algebraMap_apply]

  let f : integralClosure R D →ₐ[R] integralClosure R F :=
    ((IsScalarTower.toAlgHom R D F).comp (integralClosure R D).val).codRestrict
      (integralClosure R F) fun b => b.2.map (IsScalarTower.toAlgHom R D F)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨d, hd⟩ := hsurj y y.2
    have hdi : IsIntegral R d :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R D F) hinj).1 (by
        rw [IsScalarTower.coe_toAlgHom', hd]; exact y.2)
    exact ⟨⟨d, hdi⟩, Subtype.ext hd⟩
  let e := AlgEquiv.ofBijective f hf
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, fun Q _ => ?_⟩
  exact normal_of_ringEquiv e.symm.toRingEquiv (fun Q' _ => hnormF Q') Q

end WeilConjectures.Etale

end
