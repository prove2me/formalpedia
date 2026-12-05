-- Prove2me | solution 1 for WeilConjectures.Etale.mem_range_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:15.952342+00:00
-- url     : https://prove2.me/submissions/b0c66277-8da0-4e7b-a6d4-e81508584a84

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_range_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- Values of an étale algebra over a separably closed residue field -/
theorem _root_.solution {R B Ω : Type} [CommRing R] [CommRing B] [Field Ω] [Algebra R B]
    [Algebra.Etale R B] (P : Ideal R) [P.IsMaximal]
    (hsc : @IsSepClosed (R ⧸ P) (Ideal.Quotient.field P))
    (χ : R ⧸ P →+* Ω) (ψ : B →+* Ω) (hψ : ψ.comp (algebraMap R B) = χ.comp (Ideal.Quotient.mk P))
    (b : B) : ψ b ∈ χ.range := by
  classical
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  haveI := hsc
  letI : Algebra (R ⧸ P) Ω := χ.toAlgebra
  letI : Algebra R Ω := (χ.comp (Ideal.Quotient.mk P)).toAlgebra
  haveI : IsScalarTower R (R ⧸ P) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψa : B →ₐ[R] Ω := { ψ with commutes' := fun r ↦ RingHom.congr_fun hψ r }
  let ψ' : (R ⧸ P) ⊗[R] B →ₐ[R ⧸ P] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId (R ⧸ P) Ω) ψa fun _ _ ↦ Commute.all _ _
  have hb : ψ b = ψ' (1 ⊗ₜ b) := by simp [ψ', ψa]
  rw [hb]
  haveI := Algebra.FormallyUnramified.finite_of_free (R ⧸ P) ((R ⧸ P) ⊗[R] B)
  haveI : IsArtinianRing ((R ⧸ P) ⊗[R] B) := isArtinian_of_tower (R ⧸ P) inferInstance
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed (R ⧸ P) ((R ⧸ P) ⊗[R] B)
  have key : ∀ v : PrimeSpectrum ((R ⧸ P) ⊗[R] B) → R ⧸ P,
      (ψ'.comp e.symm.toAlgHom) v ∈ χ.range := by
    intro v
    haveI : Fintype (PrimeSpectrum ((R ⧸ P) ⊗[R] B)) := Fintype.ofFinite _
    rw [← Finset.univ_sum_single v, map_sum]
    refine Subring.sum_mem _ fun i _ ↦ ?_
    have hsingle : (Pi.single i (v i) : PrimeSpectrum ((R ⧸ P) ⊗[R] B) → R ⧸ P) =
        v i • Pi.single i 1 := by
      funext j
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have hidem : IsIdempotentElem
        (Pi.single i (1 : R ⧸ P) : PrimeSpectrum ((R ⧸ P) ⊗[R] B) → R ⧸ P) := by
      funext j
      rw [Pi.mul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hsingle, map_smul, Algebra.smul_def]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hidem.map (ψ'.comp e.symm.toAlgHom)) with h | h
    · rw [h, mul_zero]; exact ⟨0, map_zero χ⟩
    · rw [h, mul_one]; exact ⟨v i, rfl⟩
  have := key (e (1 ⊗ₜ b))
  rwa [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom,
    AlgEquiv.symm_apply_apply] at this

section LiftOutSh

variable {R : Type}
  [CommRing R]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

variable {C : Type}
  [CommRing C]
  [Algebra R C]
  (J : Ideal C)
  [HenselianRing C J]

end LiftOutSh

section Uniq

variable {R : Type}
  [CommRing R]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  {C : Type}
  [CommRing C]
  [Algebra R C]
  (J : Ideal C)
  [HenselianRing C J]

end Uniq

end WeilConjectures.Etale
end

end
