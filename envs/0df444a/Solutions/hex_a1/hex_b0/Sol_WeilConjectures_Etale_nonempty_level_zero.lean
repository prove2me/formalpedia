-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:19.515169+00:00
-- url     : https://prove2.me/submissions/5865aab5-91a4-4789-97d8-b7176e730e9f

import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange
import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Theorems.hex_25.hex_30.Thm_WeilConjectures_Etale_bijective_algebraMap_polynomialPowerQuotient_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_level_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- The level zero subscheme of $\hat U$ is nonempty -/
theorem _root_.solution (A : Type) [CommRing A] [HenselianLocalRing A] [IsDomain A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (tc : TruncationComparison A V eC) :
    letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
      (formalCompletionMap A eC).toAlgebra
    Nonempty (level (completedOpen A V eC) 0) := by
  letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
    (formalCompletionMap A eC).toAlgebra
  suffices h : Nonempty (originalLevel A V 0) by
    obtain ⟨x⟩ := h
    exact ⟨(tc.base 0).inv x⟩
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ V := by
    by_contra h
    have h2 := hV η h
    have h0 : (⊥ : Ideal A).height = 0 := by
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot]
      rfl
    change 2 ≤ (⊥ : Ideal A).height at h2
    rw [h0] at h2
    exact absurd h2 (by decide)
  let R := Polynomial.henselianOrigin A
  let Q := Polynomial.henselianPowerQuotient A (0 + 1)
  let φ : A →+* Q := algebraMap A Q
  have hφ : Function.Bijective φ := by
    have e := Polynomial.henselianPowerQuotientEquiv A 1
    have : ⇑φ = ⇑e.symm ∘ ⇑(algebraMap A (polynomialPowerQuotient A 1)) := by
      funext a
      exact (e.symm.commutes a).symm
    rw [this]
    exact e.symm.bijective.comp (bijective_algebraMap_polynomialPowerQuotient_one A)
  haveI : IsIso (CommRingCat.ofHom φ) :=
    (RingEquiv.ofBijective φ hφ).toCommRingCatIso.isIso_hom
  obtain ⟨y, hy⟩ := (Spec.map (CommRingCat.ofHom φ)).surjective η
  let mk := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (0 + 1))))
  have hcomp : mk ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) =
      Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]
    rfl
  have hx : mk y ∈ originalOpen A V := by
    change Spec.map (CommRingCat.ofHom (algebraMap A R)) (mk y) ∈ V
    rw [← Scheme.Hom.comp_apply, hcomp, hy]
    exact hη
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (originalOpen A V).ι) (g := mk) ⟨mk y, hx⟩ y rfl
  exact ⟨p⟩

end WeilConjectures.Etale
end

end
