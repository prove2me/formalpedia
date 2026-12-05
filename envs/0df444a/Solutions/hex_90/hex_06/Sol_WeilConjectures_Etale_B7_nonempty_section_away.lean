-- Prove2me | solution 1 for WeilConjectures.Etale.B7.nonempty_section_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:08.459661+00:00
-- url     : https://prove2.me/submissions/f8a69d06-d454-4b74-8f04-e9d08774d022

import Mathlib
import Theorems.hex_76.hex_ef.Thm_WeilConjectures_Etale_B7_nonempty_section_of_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.nonempty_section_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

section Lift

variable {R K Ct : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing Ct] [Algebra R Ct]

end Lift

section Main

variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]

variable (K) in
include K in

/-- Finite étale faithfully flat algebras over a localization of a quotient have a section -/
theorem _root_.solution {S : Type u} [CommRing S] (π : R →+* S)
    (hπ : Function.Surjective π) (h : S) {C : Type u} [CommRing C]
    [Algebra (Localization.Away h) C] [Algebra.Etale (Localization.Away h) C]
    [Module.Finite (Localization.Away h) C] [Module.FaithfullyFlat (Localization.Away h) C] :
    Nonempty (C →ₐ[Localization.Away h] Localization.Away h) := by
  obtain ⟨ht, rfl⟩ := hπ h
  by_cases h0 : ht = 0
  · subst h0
    have hS : Subsingleton (Localization.Away (π 0)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (π 0)) ⟨1, by simp⟩
    let ψ : C →+* Localization.Away (π 0) :=
      ⟨⟨⟨fun _ ↦ 0, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩, rfl,
        fun _ _ ↦ Subsingleton.elim _ _⟩
    exact ⟨{ ψ with commutes' := fun _ ↦ Subsingleton.elim _ _ }⟩
  · let M := Submonoid.powers ht
    have hM : M ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors h0
    let R' := Localization.Away ht
    have : IsDomain R' := IsLocalization.isDomain_localization hM
    have : IsIntegrallyClosed R' := isIntegrallyClosed_of_isLocalization R' M hM
    have hunit : ∀ y : M, IsUnit (algebraMap R K y) := fun y ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2
        (nonZeroDivisors.ne_zero (hM y.2)))
    let : Algebra R' K := (IsLocalization.lift (M := M) (S := R') hunit).toAlgebra
    have : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq fun r ↦
      (IsLocalization.lift_eq (M := M) (S := R') hunit r).symm
    have : IsFractionRing R' K := IsFractionRing.isFractionRing_of_isLocalization M R' K hM
    let π' : R' →+* Localization.Away (π ht) :=
      IsLocalization.Away.map R' (Localization.Away (π ht)) π ht
    have hπ' : Function.Surjective π' := by
      intro z
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
        (Submonoid.powers (π ht)) z
      obtain ⟨xt, rfl⟩ := hπ x
      refine ⟨IsLocalization.mk' R' xt (⟨ht ^ n, n, rfl⟩ : Submonoid.powers ht), ?_⟩
      simp only [π', IsLocalization.Away.map, IsLocalization.map_mk', map_pow]
    exact nonempty_section_of_surjective (R := R') K π' hπ'

end Main

end WeilConjectures.Etale.B7
end

end
