-- Prove2me | solution 1 for Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:34.807065+00:00
-- url     : https://prove2.me/submissions/54b01d78-b136-4e60-9c38-ac35d1d94acd

import Mathlib
import Theorems.hex_7e.hex_f2.Thm_Algebra_etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain
import Theorems.hex_04.hex_68.Thm_Ideal_faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree
import Theorems.hex_11.hex_3f.Thm_Ideal_isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization
import Theorems.hex_1c.hex_c8.Thm_Ideal_nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes
import Theorems.hex_fd.hex_52.Thm_IsRegularLocalRing_isDomain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- Purity of the branch locus over a regular local ring of dimension two -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (hunr : ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) ≠ IsLocalRing.maximalIdeal R → Algebra.IsUnramifiedAt R Q) :
    Algebra.Etale R B := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [← Algebra.etaleLocus_eq_univ_iff_etale, Set.eq_univ_iff_forall]
  intro P
  have := P.isPrime
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ P.asIdeal)
  have hp' : p ∈ minimalPrimes B := hp
  have : p.IsPrime := hp.1.1

  have : IsIntegrallyClosed (B ⧸ p) :=
    Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization B hB p hp'
  have : FaithfulSMul R (B ⧸ p) :=
    Ideal.faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree R B hp'
  have : Module.Finite R (B ⧸ p) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R p).toLinearMap
      (Ideal.Quotient.mkₐ_surjective R p)

  have e : ∀ (Q' : Ideal (B ⧸ p)) [Q'.IsPrime],
      Nonempty (Localization.AtPrime (Q'.comap (Ideal.Quotient.mk p)) ≃ₐ[R]
        Localization.AtPrime Q') :=
    fun Q' _ =>
      Ideal.nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes R
        (fun Q _ => (hB Q).1) hp' Q'

  have : Algebra.Etale R (B ⧸ p) := by
    refine Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain R hdim (B ⧸ p) ?_
    intro Q' _ hQ'
    obtain ⟨e'⟩ := e Q'
    have hcomap : (Q'.comap (Ideal.Quotient.mk p)).comap (algebraMap R B)
        = Q'.comap (algebraMap R (B ⧸ p)) := Ideal.ext fun r => Iff.rfl
    have : Algebra.IsUnramifiedAt R (Q'.comap (Ideal.Quotient.mk p)) :=
      hunr _ (by rw [hcomap]; exact hQ')
    exact Algebra.FormallyUnramified.of_equiv e'

  obtain ⟨P', hP', hPP'⟩ : ∃ P' : Ideal (B ⧸ p), P'.IsPrime ∧
      P'.comap (Ideal.Quotient.mk p) = P.asIdeal := by
    refine ⟨P.asIdeal.map (Ideal.Quotient.mk p),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hpP), ?_⟩
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hpP
  have := hP'
  obtain ⟨e'⟩ := e P'
  have hloc : Algebra.etaleLocus R (B ⧸ p) = Set.univ :=
    Algebra.etaleLocus_eq_univ_iff.mpr inferInstance
  have h1 : Algebra.IsEtaleAt R P' :=
    Algebra.mem_etaleLocus_iff.mp
      (hloc ▸ Set.mem_univ (⟨P', hP'⟩ : PrimeSpectrum (B ⧸ p)))
  have h2 : Algebra.IsEtaleAt R (P'.comap (Ideal.Quotient.mk p)) :=
    Algebra.FormallyEtale.of_equiv e'.symm
  have hPeq : P = ⟨P'.comap (Ideal.Quotient.mk p), inferInstance⟩ := PrimeSpectrum.ext hPP'.symm
  rw [hPeq]
  exact h2

end
