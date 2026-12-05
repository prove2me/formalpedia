-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_lift_OSh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:40.971157+00:00
-- url     : https://prove2.me/submissions/829de6e0-8fd3-47a5-a584-7087ce18ed94

import Mathlib
import Theorems.hex_29.hex_90.Thm_WeilConjectures_Etale_exists_standardEtale_lift_OSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_lift_OSh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale

universe u

private theorem exists_standardEtale_away {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (Q : Ideal A) [Q.IsPrime] :
    ∃ f : A, f ∉ Q ∧ Nonempty (StandardEtalePresentation R (Localization.Away f)) := by
  have : Algebra.IsEtaleAt R Q := Algebra.FormallyEtale.comp R A (Localization.AtPrime Q)
  obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  exact ⟨f, hf, h.nonempty_standardEtalePresentation⟩

/-- Lifting points of an étale algebra to the strict henselization -/
theorem _root_.solution
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Algebra R (OSh s)] (β : A →+* Ω)
    (hβ : β.comp (algebraMap R A) = (shToΩ s).hom.comp (algebraMap R (OSh s))) :
    ∃ χ : A →ₐ[R] OSh s, ∀ a, shToΩ s (χ a) = β a := by
  let Q : Ideal A := RingHom.ker β
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, ⟨P⟩⟩ := exists_standardEtale_away (R := R) Q
  have hβf : β f ≠ 0 := fun h0 ↦ hfQ h0
  have hβu : ∀ y : Submonoid.powers f, IsUnit (β y) := by
    rintro ⟨_, n, rfl⟩
    simpa using (isUnit_iff_ne_zero.2 hβf).pow n
  let βf : Localization.Away f →+* Ω := IsLocalization.lift hβu
  have hβf_eq (a : A) : βf (algebraMap A (Localization.Away f) a) = β a := IsLocalization.lift_eq _ a
  let β' : P.Ring →+* Ω := βf.comp P.equivRing.symm.toRingHom
  have hβ' : β'.comp (algebraMap R P.Ring) = (shToΩ s).hom.comp (algebraMap R (OSh s)) := by
    ext r
    change βf (P.equivRing.symm (algebraMap R P.Ring r)) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R A (Localization.Away f), hβf_eq]
    exact congrArg (fun ψ : R →+* Ω ↦ ψ r) hβ
  obtain ⟨χ, hχ⟩ := WeilConjectures.Etale.exists_standardEtale_lift_OSh s P.P β' hβ'
  refine ⟨(χ.comp P.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom R A (Localization.Away f)), ?_⟩
  intro a
  change shToΩ s (χ (P.equivRing (algebraMap A (Localization.Away f) a))) = β a
  rw [hχ]
  change βf (P.equivRing.symm (P.equivRing _)) = β a
  rw [AlgEquiv.symm_apply_apply, hβf_eq]
end

end
