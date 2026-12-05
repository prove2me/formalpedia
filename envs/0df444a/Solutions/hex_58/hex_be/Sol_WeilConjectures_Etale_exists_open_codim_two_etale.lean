-- Prove2me | solution 1 for WeilConjectures.Etale.exists_open_codim_two_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:01.031642+00:00
-- url     : https://prove2.me/submissions/1e20ba50-1e8f-4a18-94db-0ba826174076

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Theorems.hex_da.hex_57.Thm_PrimeSpectrum_height_ge_two_of_finite_integral_preimage
import Theorems.hex_f2.hex_d2.Thm_WeilConjectures_Etale_exists_mem_vanishingIdeal_compl_etaleLocus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_open_codim_two_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- Étaleness off codimension two from height one primes -/
theorem _root_.solution (A A₂ B₂ C : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing A₂] [IsDomain A₂] [Algebra A A₂] [FaithfulSMul A A₂]
    [Module.Finite A A₂] [CommRing B₂] [CommRing C] [Algebra A₂ B₂] [Algebra B₂ C]
    [Algebra A₂ C] [IsScalarTower A₂ B₂ C] [Algebra A C] [IsScalarTower A A₂ C]
    [Algebra.FinitePresentation B₂ C] (f : A) (hf0 : f ≠ 0)
    (hf : ∀ (Q : Ideal C) [Q.IsPrime], algebraMap A C f ∉ Q → Algebra.IsEtaleAt B₂ Q)
    (hp : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → f ∈ p →
      ∀ (Q : Ideal C) [Q.IsPrime], Disjoint (Q : Set C) (p.primeCompl.map (algebraMap A C)) →
        Algebra.IsEtaleAt B₂ Q) :
    ∃ V : TopologicalSpace.Opens (PrimeSpectrum A₂), PrimeSpectrum.ComplementCodimAtLeastTwo V ∧
      ∀ (Q : Ideal C) [hQ : Q.IsPrime],
        (⟨Q.comap (algebraMap A₂ C), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V →
          Algebra.IsEtaleAt B₂ Q := by
  classical
  set I := PrimeSpectrum.vanishingIdeal (Algebra.etaleLocus B₂ C)ᶜ
  set J₀ := I.comap (algebraMap A₂ C)
  refine ⟨⟨(PrimeSpectrum.zeroLocus (J₀ : Set A₂))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩, ?_, ?_⟩
  ·
    intro q hq
    have hJq : J₀ ≤ q.asIdeal := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hq
    by_contra hlt
    push Not at hlt
    have hq1 : q.asIdeal.height ≤ 1 := Order.le_of_lt_add_one hlt
    set p₀ := q.asIdeal.comap (algebraMap A A₂)
    haveI hp₀ : p₀.IsPrime := Ideal.comap_isPrime _ _

    have hp₀1 : p₀.height ≤ 1 := by
      by_contra h2
      push Not at h2
      have h2' : 2 ≤ p₀.height := Order.add_one_le_of_lt h2
      have := PrimeSpectrum.height_ge_two_of_finite_integral_preimage A A₂
        {(⟨p₀, hp₀⟩ : PrimeSpectrum A)} (fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact h2')
        q rfl
      exact absurd (this.trans hq1) (by norm_num)
    by_cases hfp : f ∈ p₀
    ·
      have hne : p₀ ≠ ⊥ := fun h ↦ hf0 (by
        have : f ∈ (⊥ : Ideal A) := h ▸ hfp
        simpa using this)
      have hh : p₀.height = 1 :=
        le_antisymm hp₀1 (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne))
      obtain ⟨x, ⟨t, ht, rfl⟩, hxI⟩ := exists_mem_vanishingIdeal_compl_etaleLocus B₂ C _
        (hp p₀ hh hfp)
      have : algebraMap A A₂ t ∈ J₀ := by
        change algebraMap A₂ C (algebraMap A A₂ t) ∈ I
        rwa [← IsScalarTower.algebraMap_apply]
      exact ht (hJq this)
    · obtain ⟨x, ⟨k, rfl⟩, hxI⟩ := exists_mem_vanishingIdeal_compl_etaleLocus B₂ C
        (Submonoid.powers (algebraMap A C f)) (fun Q _ hQ ↦ hf Q fun hfQ ↦
          Set.disjoint_left.mp hQ hfQ (Submonoid.mem_powers _))
      have : algebraMap A A₂ f ^ k ∈ J₀ := by
        change algebraMap A₂ C (algebraMap A A₂ f ^ k) ∈ I
        rwa [map_pow, ← IsScalarTower.algebraMap_apply]
      exact hfp (q.isPrime.mem_of_pow_mem k (hJq this))
  ·
    intro Q hQ hQV
    by_contra hne
    have hmem : (⟨Q, hQ⟩ : PrimeSpectrum C) ∈ (Algebra.etaleLocus B₂ C)ᶜ := hne
    apply hQV
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ hmem

end WeilConjectures.Etale
end

end
