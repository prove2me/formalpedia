-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_aux
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:14.3995+00:00
-- url     : https://prove2.me/submissions/7ac9f187-977a-41c8-b71e-94bab2809618

import Mathlib
import Definitions.hex_19.hex_d4.Def_WeilConjectures_Etale_IsUnramifiedAtIntegralClosureTensorAdjoinRootDefs
import Theorems.hex_7a.hex_81.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_of_algEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_aux`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

/-- Unramifiedness of the integral closure over a localized prime (auxiliary form) -/
theorem _root_.solution
    {A BA B L O A₁ B' : Type*} [CommRing A] [CommRing BA] [CommRing B] [Field L]
    [CommRing O] [CommRing A₁] [CommRing B']
    [Algebra A BA] [Algebra A B] [Algebra A L] [Algebra BA B] [Algebra BA L] [Algebra B L]
    [IsScalarTower A BA B] [IsScalarTower A BA L] [IsScalarTower BA B L] [Algebra.IsIntegral A BA]
    (m : Ideal BA) [m.IsPrime] [IsLocalization.AtPrime B m]
    [Algebra A O] [Algebra A₁ O] [Algebra A₁ B'] [Algebra B B']
    [IsScalarTower A O (O ⊗[A₁] B')] (π : A)
    (ι : (O ⊗[A] L) ≃+* Localization.Away (algebraMap A (O ⊗[A₁] B') π))
    (hιl : ∀ o : O, ι (o ⊗ₜ 1) = algebraMap _ _ (o ⊗ₜ[A₁] (1 : B')))
    (hιr : ∀ b : B, ι ((1 : O) ⊗ₜ algebraMap B L b) =
      algebraMap _ _ ((1 : O) ⊗ₜ[A₁] algebraMap B B' b))
    (hint : ∀ x : Localization.Away (algebraMap A (O ⊗[A₁] B') π), IsIntegral O x →
      ∃ s : O ⊗[A₁] B', algebraMap _ _ s = x)
    (hj : Function.Injective (algebraMap (O ⊗[A₁] B')
      (Localization.Away (algebraMap A (O ⊗[A₁] B') π))))
    [Algebra.FormallyUnramified O (O ⊗[A₁] B')]
    (hAS : ∀ a : A, algebraMap A (O ⊗[A₁] B') a = (1 : O) ⊗ₜ algebraMap B B' (algebraMap A B a))
    (hSint : ∀ z : O ⊗[A₁] B',
      letI := ((Algebra.TensorProduct.includeRight (R := A₁) (A := O) (B := B')).toRingHom.comp
        (algebraMap B B')).toAlgebra
      IsIntegral B z)
    (Q : Ideal (integralClosure O (O ⊗[A] L))) [Q.IsPrime]
    (hQ : ∀ s ∈ m.primeCompl, integralClosureTensorMap A BA L O s ∉ Q) :
    Algebra.IsUnramifiedAt O Q := by
  let ιₐ : (O ⊗[A] L) ≃ₐ[O] Localization.Away (algebraMap A (O ⊗[A₁] B') π) :=
    AlgEquiv.ofRingEquiv (f := ι) fun o => by
      have h1 : algebraMap O (O ⊗[A] L) o = o ⊗ₜ 1 := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      have h2 : algebraMap O (O ⊗[A₁] B') o = o ⊗ₜ 1 := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact (congrArg ι h1).trans ((hιl o).trans ((congrArg _ h2.symm).trans
        (IsScalarTower.algebraMap_apply O (O ⊗[A₁] B') _ o).symm))
  let _ : Algebra B (O ⊗[A₁] B') :=
    ((Algebra.TensorProduct.includeRight (R := A₁) (A := O) (B := B')).toRingHom.comp
      (algebraMap B B')).toAlgebra
  let _ : Algebra BA (O ⊗[A₁] B') :=
    ((algebraMap B (O ⊗[A₁] B')).comp (algebraMap BA B)).toAlgebra
  have : IsScalarTower BA B (O ⊗[A₁] B') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A BA (O ⊗[A₁] B') :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := BA) (A := O ⊗[A₁] B') fun a => by
    rw [hAS, IsScalarTower.algebraMap_apply A BA B]; rfl
  refine isUnramifiedAt_integralClosure_of_algEquiv hj ιₐ hint (integralClosureTensorMap A BA L O)
    m.primeCompl (fun b => ?_) (fun s hs => ?_) (fun y => ?_) Q hQ
  · show ι ((1 : O) ⊗ₜ algebraMap BA L b) = _
    rw [IsScalarTower.algebraMap_apply BA B L, hιr]; rfl
  · exact (IsLocalization.map_units B (⟨s, hs⟩ : m.primeCompl)).map (algebraMap B (O ⊗[A₁] B'))
  · obtain ⟨⟨s, hs⟩, hsy⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization m.primeCompl (Rₘ := B) y (hSint y)
    refine ⟨s, hs, ?_⟩
    have hA : IsIntegral A (s • y) := isIntegral_trans (R := A) (A := BA) _ hsy
    rw [← Algebra.smul_def]
    exact hA.tower_top.map (IsScalarTower.toAlgHom O (O ⊗[A₁] B') _)

end WeilConjectures.Etale

end
