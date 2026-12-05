-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_mapAlg_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:00.740315+00:00
-- url     : https://prove2.me/submissions/3f544cea-b7e2-48b0-ab5d-f3878efc2591

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_mapAlg_of_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale

universe u v w

section RatPt

set_option backward.isDefEq.respectTransparency false in

/-- Residue field maps are bijective when the target field is reached by fractions -/
theorem _root_.solution {S T K : Type*} [CommRing S] [CommRing T] [Field K] [Algebra S T]
    (φ : T →+* K) (q : Ideal S) [q.IsPrime] (Q : Ideal T) [Q.IsPrime] [Q.LiesOver q]
    (hQ : RingHom.ker φ = Q)
    (hsurj : ∀ y : K, ∃ a b : S, φ (algebraMap S T b) ≠ 0 ∧
      y * φ (algebraMap S T b) = φ (algebraMap S T a)) :
    Function.Bijective (Ideal.ResidueField.mapₐ q Q (Algebra.ofId S T) (Q.over_def q)) := by
  subst hQ
  let φ' : (RingHom.ker φ).ResidueField →+* K :=
    Ideal.ResidueField.lift _ φ (fun x hx ↦ hx) (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit (fun h ↦ hx h))
  have hφ' : ∀ t : T, φ' (algebraMap T _ t) = φ t := fun t ↦ by
    simp [φ']
  have hinj : Function.Injective φ' := φ'.injective
  refine ⟨RingHom.injective _, fun z ↦ ?_⟩
  obtain ⟨a, b, hb, hab⟩ := hsurj (φ' z)
  have hm : ∀ s : S, φ' (Ideal.ResidueField.mapₐ q (RingHom.ker φ) (Algebra.ofId S T)
      ((RingHom.ker φ).over_def q) (algebraMap S _ s)) = φ (algebraMap S T s) := fun s ↦ by
    rw [Ideal.ResidueField.mapₐ_apply, Ideal.ResidueField.map_algebraMap]
    exact hφ' _
  have hb' : algebraMap S q.ResidueField b ≠ 0 := by
    intro h
    apply hb
    rw [← hm, h, map_zero, map_zero]
  refine ⟨algebraMap S q.ResidueField a / algebraMap S q.ResidueField b, hinj ?_⟩
  rw [map_div₀, map_div₀, hm, hm, div_eq_iff hb]
  exact hab.symm

end RatPt

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A : Type u) (B : Type v) (C : Type w) (A₁ : Type*) [CommRing A] [CommRing B] [CommRing C]
  [CommRing A₁] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra A A₁]

end BaseChange

end WeilConjectures.Etale

end
