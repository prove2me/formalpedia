-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_integralClosure_of_algEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:05.056521+00:00
-- url     : https://prove2.me/submissions/83d4f536-5c9d-4d00-955a-95932051e46f

import Mathlib
import Theorems.hex_e4.hex_06.Thm_WeilConjectures_Etale_isUnramifiedAt_of_isLocalization_of_formallyUnramified

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_integralClosure_of_algEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Unramifiedness of an integral closure through a comparison isomorphism -/
theorem _root_.solution
    {O P S T BA : Type*} [CommRing O] [CommRing P] [CommRing S] [CommRing T] [CommRing BA]
    [Algebra O P] [Algebra O S] [Algebra O T] [Algebra S T] [IsScalarTower O S T]
    [Algebra BA S] (hj : Function.Injective (algebraMap S T))
    (ι : P ≃ₐ[O] T)
    (hint : ∀ x : T, IsIntegral O x → ∃ s : S, algebraMap S T s = x)
    (f : BA →+* integralClosure O P) (M : Submonoid BA)
    (hf : ∀ b, ι (f b) = algebraMap S T (algebraMap BA S b))
    (hunit : ∀ s ∈ M, IsUnit (algebraMap BA S s))
    (hloc : ∀ y : S, ∃ s ∈ M, IsIntegral O (algebraMap S T (algebraMap BA S s * y)))
    [Algebra.FormallyUnramified O S]
    (Q : Ideal (integralClosure O P)) [Q.IsPrime] (hQ : ∀ s ∈ M, f s ∉ Q) :
    Algebra.IsUnramifiedAt O Q := by
  let W := integralClosure O P
  have hex : ∀ x : W, ι x ∈ (algebraMap S T).range := fun x => by
    obtain ⟨s, hs⟩ := hint _ (x.2.map ι.toAlgHom)
    exact ⟨s, hs⟩
  let jr : S ≃+* (algebraMap S T).range :=
    RingEquiv.ofBijective (algebraMap S T).rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), (algebraMap S T).rangeRestrict_surjective⟩
  let ψ : W →+* S := jr.symm.toRingHom.comp
    ((ι.toRingHom.comp W.val.toRingHom).codRestrict (algebraMap S T).range hex)
  have hψ : ∀ x : W, algebraMap S T (ψ x) = ι x := fun x => by
    have h1 : jr (ψ x) = ⟨ι x, hex x⟩ := jr.apply_symm_apply _
    exact congrArg Subtype.val h1
  let _ : Algebra W S := ψ.toAlgebra
  have hψalg : ∀ x : W, algebraMap W S x = ψ x := fun _ => rfl
  have : IsScalarTower O W S := IsScalarTower.of_algebraMap_eq fun o => hj (by
    rw [hψalg, hψ, ← IsScalarTower.algebraMap_apply]
    exact (ι.commutes o).symm)
  have hψf : ∀ b, ψ (f b) = algebraMap BA S b := fun b => hj (by rw [hψ, hf])
  let Tm : Submonoid W := M.map f
  have hloc' : IsLocalization Tm S := by
    refine ⟨?_, fun y => ?_, fun {x y} h => ⟨1, ?_⟩⟩
    · rintro ⟨_, s, hs, rfl⟩
      rw [hψalg, hψf]; exact hunit s hs
    · obtain ⟨s, hs, hint'⟩ := hloc y
      let z : P := ι.symm (algebraMap S T (algebraMap BA S s * y))
      have hz : IsIntegral O z := hint'.map ι.symm.toAlgHom
      refine ⟨⟨⟨z, hz⟩, ⟨f s, s, hs, rfl⟩⟩, hj ?_⟩
      simp only
      rw [hψalg, hψalg, hψ, hψf, map_mul]
      show _ = ι (ι.symm _)
      rw [AlgEquiv.apply_symm_apply, map_mul, mul_comm]
    · have : ι x = ι y := by rw [← hψ, ← hψ]; exact congrArg _ h
      simp [Subtype.ext (ι.injective this)]
  refine isUnramifiedAt_of_isLocalization_of_formallyUnramified (S := S) Tm Q ?_
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ hsQ
  exact hQ s hs hsQ

end WeilConjectures.Etale

end
