-- Prove2me | solution 1 for WeilConjectures.Etale.exists_pairHenselization_origin_algEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:16.453354+00:00
-- url     : https://prove2.me/submissions/77b1650f-b263-4fcc-9be6-d2ceda4c250c

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_pairHenselization_origin_algEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing Polynomial
open WeilConjectures.PoincareDuality.AcycLocal
open WeilConjectures.ArtinApprox

namespace WeilConjectures.Etale

private theorem tIdeal_maximalIdeal_eq_originPolynomialIdeal (A : Type) [CommRing A] [IsLocalRing A] :
    tIdeal A (maximalIdeal A) = Polynomial.originPolynomialIdeal A := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simpa [Polynomial.originPolynomialIdeal, Polynomial.constantCoeff] using ha
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [Polynomial.originPolynomialIdeal, Polynomial.constantCoeff]
  · intro f hf
    have hf' : f.coeff 0 ∈ maximalIdeal A := by
      simpa [Polynomial.originPolynomialIdeal, Polynomial.constantCoeff] using hf
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
    have hfg : f = C (f.coeff 0) + X * g := by rw [← hg]; ring
    rw [hfg]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf'))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

/-- The two models of $A\{t\}$ agree -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A] :
    Nonempty (THens A (maximalIdeal A) ≃ₐ[(Polynomial A)] Polynomial.henselianOrigin A) := by
  classical
  have hJo : tIdeal A (maximalIdeal A) = originPolynomialIdeal A :=
    tIdeal_maximalIdeal_eq_originPolynomialIdeal A
  have hJmax : (tIdeal A (maximalIdeal A)).IsMaximal := hJo ▸ inferInstance

  let L := originPolynomialLocalization A
  let H₁ := THens A (maximalIdeal A)
  let H₂ := henselianOrigin A

  have hm₁ : maximalIdeal H₁ =
      (tIdeal A (maximalIdeal A)).map (algebraMap (Polynomial A) H₁) :=
    maximalIdeal_pairHenselization _
  have hm₂ : maximalIdeal H₂ = (maximalIdeal L).map (algebraMap L H₂) :=
    maximalIdeal_pairHenselization _
  have hmL : maximalIdeal L = (originPolynomialIdeal A).map (algebraMap (Polynomial A) L) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm

  have h₁ : (tIdeal A (maximalIdeal A)).map (algebraMap (Polynomial A) H₂) ≤ maximalIdeal H₂ := by
    rw [IsScalarTower.algebraMap_eq (Polynomial A) L H₂, ← Ideal.map_map, hJo, ← hmL, hm₂]
  let φ : H₁ →ₐ[Polynomial A] H₂ := pairHenselizationLift (I := tIdeal A (maximalIdeal A)) h₁

  have hcomap : (maximalIdeal H₁).comap (algebraMap (Polynomial A) H₁) = originPolynomialIdeal A := by
    rw [← hJo]
    refine (Ideal.IsMaximal.eq_of_le hJmax
      (Ideal.comap_ne_top _ (maximalIdeal.isMaximal H₁).ne_top) ?_).symm
    rw [hm₁]
    exact Ideal.le_comap_map
  have hunit : ∀ s : (originPolynomialIdeal A).primeCompl,
      IsUnit (algebraMap (Polynomial A) H₁ s) := by
    intro s
    by_contra h
    have hs : (s : Polynomial A) ∈ (maximalIdeal H₁).comap (algebraMap (Polynomial A) H₁) :=
      Ideal.mem_comap.2 ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 h))
    rw [hcomap] at hs
    exact s.2 hs
  let ι : L →+* H₁ := IsLocalization.lift (S := L) hunit
  have hι : ι.comp (algebraMap (Polynomial A) L) = algebraMap (Polynomial A) H₁ :=
    IsLocalization.lift_comp hunit
  let _ : Algebra L H₁ := ι.toAlgebra

  have h₂ : (maximalIdeal L).map (algebraMap L H₁) ≤ maximalIdeal H₁ := by
    rw [hmL, Ideal.map_map]
    change (originPolynomialIdeal A).map (ι.comp (algebraMap (Polynomial A) L)) ≤ _
    rw [hι, ← hJo, hm₁]
  let ψ : H₂ →ₐ[L] H₁ := pairHenselizationLift (I := maximalIdeal L) h₂
  have hψP : ∀ p : Polynomial A, ψ (algebraMap (Polynomial A) H₂ p) =
      algebraMap (Polynomial A) H₁ p := by
    intro p
    rw [IsScalarTower.algebraMap_apply (Polynomial A) L H₂, ψ.commutes]
    exact RingHom.congr_fun hι p
  let ψP : H₂ →ₐ[Polynomial A] H₁ := { (ψ : H₂ →+* H₁) with commutes' := hψP }

  have e₁ : ψP.comp φ = AlgHom.id (Polynomial A) H₁ :=
    pairHenselization_algHom_ext (I := tIdeal A (maximalIdeal A)) hm₁.ge _ _

  have hφι : (φ : H₁ →+* H₂).comp ι = algebraMap L H₂ := by
    apply IsLocalization.ringHom_ext (originPolynomialIdeal A).primeCompl
    rw [RingHom.comp_assoc, hι, AlgHom.comp_algebraMap]
    exact IsScalarTower.algebraMap_eq (Polynomial A) L H₂
  let φψ : H₂ →ₐ[L] H₂ :=
    { (φ : H₁ →+* H₂).comp (ψ : H₂ →+* H₁) with
      commutes' := fun l ↦ by
        change φ (ψ (algebraMap L H₂ l)) = algebraMap L H₂ l
        rw [ψ.commutes]
        exact RingHom.congr_fun hφι l }
  have e₂ : φψ = AlgHom.id L H₂ :=
    pairHenselization_algHom_ext (I := maximalIdeal L) hm₂.ge _ _
  exact ⟨AlgEquiv.ofAlgHom φ ψP (AlgHom.ext fun x ↦ AlgHom.congr_fun e₂ x) e₁⟩

end WeilConjectures.Etale
end

end
