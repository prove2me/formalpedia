-- Prove2me | solution 1 for WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:54.539511+00:00
-- url     : https://prove2.me/submissions/16834d40-dd6b-4698-af0e-6675e5ad5ce9

import Mathlib
import Theorems.hex_4a.hex_e8.Thm_WeilConjectures_Etale_isLocalization_adjoinRoot_map
import Theorems.hex_4e.hex_82.Thm_WeilConjectures_Etale_isLocalization_atPrime_of_eq
import Theorems.hex_40.hex_90.Thm_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_86.hex_d7.Thm_IsRegularLocalRing_uniqueFactorizationMonoid_of_ringKrullDim_le_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isIntegrallyClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- $D[x]/(x^n-\varpi)$ is integrally closed -/
theorem _root_.solution {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] (ϖ : D) (n : ℕ) (hn : IsUnit (n : D)) (h0 : ϖ ≠ 0)
    (f : D[X]) (hf : f = X ^ n - C ϖ) [IsDomain (AdjoinRoot f)]
    (hreg : ∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal], AdjoinRoot.root f ∈ m →
      IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2) :
    IsIntegrallyClosed (AdjoinRoot f) := by
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hn
    · exact h
  have hmonic : f.Monic := hf ▸ monic_X_pow_sub_C ϖ hnpos.ne'
  have hϖx : AdjoinRoot.of f ϖ = AdjoinRoot.root f ^ n := by
    have h : AdjoinRoot.mk f (X ^ n - C ϖ) = 0 := by
      rw [← hf]
      exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h.symm
  refine IsIntegrallyClosed.of_localization_maximal fun m _ hm ↦ ?_
  by_cases hx : AdjoinRoot.root f ∈ m
  · obtain ⟨hr, hd⟩ := hreg m hx
    haveI := IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two
      (Localization.AtPrime m) hd.le
    infer_instance
  · have hpow : Submonoid.powers ϖ ≤ nonZeroDivisors D :=
      powers_le_nonZeroDivisors_of_noZeroDivisors h0
    haveI : IsIntegrallyClosed (Localization.Away ϖ) :=
      isIntegrallyClosed_of_isLocalization (Localization.Away ϖ) (Submonoid.powers ϖ) hpow
    haveI : IsDomain (Localization.Away ϖ) :=
      IsLocalization.isDomain_localization hpow
    have hϖ' : IsUnit (algebraMap D (Localization.Away ϖ) ϖ) :=
      IsLocalization.Away.algebraMap_isUnit ϖ
    have hn' : IsUnit ((n : ℕ) : Localization.Away ϖ) := by
      have := hn.map (algebraMap D (Localization.Away ϖ))
      rwa [map_natCast] at this
    have hf' : f.map (algebraMap D (Localization.Away ϖ)) =
        X ^ n - C (algebraMap D (Localization.Away ϖ) ϖ) := by
      rw [hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    haveI het : Algebra.Etale (Localization.Away ϖ)
        (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))) := by
      rw [hf']
      exact (AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit n _ hn' hϖ').1
    letI : Algebra (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))) :=
      (AdjoinRoot.map (algebraMap D (Localization.Away ϖ)) f
        (f.map (algebraMap D (Localization.Away ϖ))) dvd_rfl).toAlgebra
    haveI hloc : IsLocalization
        (Algebra.algebraMapSubmonoid (AdjoinRoot f) (Submonoid.powers ϖ))
        (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))) :=
      isLocalization_adjoinRoot_map (Submonoid.powers ϖ) f hmonic rfl
    haveI hmprime : m.IsPrime := hm.isPrime
    have hdisj : Disjoint
        ((Algebra.algebraMapSubmonoid (AdjoinRoot f) (Submonoid.powers ϖ) :
          Submonoid (AdjoinRoot f)) : Set (AdjoinRoot f)) (m : Set (AdjoinRoot f)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ hmem
      have h1 : (AdjoinRoot.root f ^ n) ^ k ∈ m := by
        have h2 : algebraMap D (AdjoinRoot f) (ϖ ^ k) = (AdjoinRoot.root f ^ n) ^ k := by
          rw [map_pow, ← hϖx]
          rfl
        rw [← h2]
        exact hmem
      exact hx (hmprime.mem_of_pow_mem _ (hmprime.mem_of_pow_mem _ h1))
    let q : Ideal (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))) :=
      m.map (algebraMap (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))))
    haveI hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid (AdjoinRoot f) (Submonoid.powers ϖ)) _ m hmprime hdisj
    have hqc : q.comap (algebraMap (AdjoinRoot f)
        (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ))))) = m :=
      IsLocalization.under_map_of_isPrime_disjoint
        (Algebra.algebraMapSubmonoid (AdjoinRoot f) (Submonoid.powers ϖ)) _ hmprime hdisj
    haveI hT : IsIntegrallyClosed (Localization.AtPrime q) :=
      (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
        (Localization.Away ϖ) (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))) q
        (Localization.AtPrime q)).2
    haveI hcprime : (q.comap (algebraMap (AdjoinRoot f)
        (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))))).IsPrime :=
      Ideal.comap_isPrime _ _
    have hloc2 : IsLocalization.AtPrime (Localization.AtPrime q)
        (q.comap (algebraMap (AdjoinRoot f)
          (AdjoinRoot (f.map (algebraMap D (Localization.Away ϖ)))))) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Algebra.algebraMapSubmonoid (AdjoinRoot f) (Submonoid.powers ϖ))
        (Localization.AtPrime q) q
    haveI hloc3 : IsLocalization.AtPrime (Localization.AtPrime q) m :=
      isLocalization_atPrime_of_eq _ m hqc hloc2
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime q)
        (Localization.AtPrime m)).toRingEquiv

end WeilConjectures.Etale
end

end
