-- Prove2me | solution 1 for Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:01.148172+00:00
-- url     : https://prove2.me/submissions/aaa4aed9-4851-4538-99c0-eaa902989cec

import Mathlib
import Theorems.hex_3f.hex_fb.Thm_Algebra_isUnramifiedAt_of_forall_le_height_eq_one_of_free_of_isIntegrallyClosed
import Theorems.hex_fd.hex_52.Thm_IsRegularLocalRing_isDomain
import Theorems.hex_86.hex_d7.Thm_IsRegularLocalRing_uniqueFactorizationMonoid_of_ringKrullDim_le_two
import Theorems.hex_2a.hex_46.Thm_Module_free_of_isIntegrallyClosed_of_finite_of_isRegularLocalRing_of_ringKrullDim_le_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- Purity of the branch locus in dimension two, integral case -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (C : Type u) [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra R C] [Module.Finite R C]
    [FaithfulSMul R C]
    (hC : ∀ (Q : Ideal C) [Q.IsPrime],
      Q.comap (algebraMap R C) ≠ IsLocalRing.maximalIdeal R → Algebra.IsUnramifiedAt R Q) :
    Algebra.Etale R C := by

  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : UniqueFactorizationMonoid R :=
    IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two R hdim.le
  have : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : Module.Free R C :=
    Module.free_of_isIntegrallyClosed_of_finite_of_isRegularLocalRing_of_ringKrullDim_le_two
      R hdim.le C
  have : IsNoetherianRing C := IsNoetherianRing.of_finite R C
  have : Algebra.FinitePresentation R C := Algebra.FinitePresentation.of_finiteType.mp inferInstance

  have hm : (IsLocalRing.maximalIdeal R).height = 2 := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    exact (WithBot.coe_eq_ofNat 2 _).mp h
  have hht : ∀ (Q : Ideal C) [Q.IsPrime], Q.height ≤ 1 → Algebra.IsUnramifiedAt R Q := by
    intro Q _ hQ
    refine hC Q fun h => ?_
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q
    have h2 : (Q.under R).height ≤ 1 := (le_self_add.trans h1.ge).trans hQ
    rw [Ideal.under_def, h, hm] at h2
    exact absurd h2 (by decide)

  have hbot : Algebra.IsUnramifiedAt R (⊥ : Ideal C) :=
    hht ⊥ (by rw [Ideal.height_bot]; exact zero_le_one)
  have : IsFractionRing C (Localization.AtPrime (⊥ : Ideal C)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal C).primeCompl)
  have : Algebra.FormallyUnramified R (FractionRing C) :=
    Algebra.FormallyUnramified.of_equiv
      ((FractionRing.algEquiv C (Localization.AtPrime (⊥ : Ideal C))).symm.restrictScalars R)
  have : FaithfulSMul R (FractionRing C) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R C (FractionRing C)]
    exact (IsFractionRing.injective C (FractionRing C)).comp
      (FaithfulSMul.algebraMap_injective R C)
  let := FractionRing.liftAlgebra R (FractionRing C)
  have : Algebra.FormallyUnramified (FractionRing R) (FractionRing C) :=
    Algebra.FormallyUnramified.of_restrictScalars R (FractionRing R) (FractionRing C)
  have : Algebra.EssFiniteType (FractionRing R) (FractionRing C) :=
    Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing C)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing C) :=
    (Algebra.FormallyUnramified.iff_isSeparable (FractionRing R) (FractionRing C)).mp inferInstance

  have hunr : Algebra.FormallyUnramified R C := by
    rw [Algebra.formallyUnramified_iff_forall]
    intro P
    exact Algebra.isUnramifiedAt_of_forall_le_height_eq_one_of_free_of_isIntegrallyClosed
      R (FractionRing R) C (FractionRing C) P.asIdeal (fun Q _ _ hQ => hht Q hQ.le)

  exact Algebra.Etale.of_formallyUnramified_of_flat

end
