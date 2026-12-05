-- Prove2me | solution 1 for WeilConjectures.Etale.isDiscreteValuationRing_localization_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:43.852922+00:00
-- url     : https://prove2.me/submissions/69a0b735-3c43-445c-945b-e05ae3d931fb

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isDiscreteValuationRing_localization_span_singleton`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- Localization at a principal prime is a discrete valuation ring -/
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (ϖ : R) (h0 : ϖ ≠ 0) [hprime : (Ideal.span {ϖ}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {ϖ})) ∧
      Irreducible (algebraMap R (Localization.AtPrime (Ideal.span {ϖ})) ϖ) := by
  have hmax : maximalIdeal (Localization.AtPrime (Ideal.span {ϖ})) =
      Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span {ϖ})) ϖ} := by
    have h : Ideal.map (algebraMap R (Localization.AtPrime (Ideal.span {ϖ}))) (Ideal.span {ϖ}) =
        maximalIdeal (Localization.AtPrime (Ideal.span {ϖ})) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {ϖ})
        (Localization.AtPrime (Ideal.span {ϖ}))
    have h2 : Ideal.map (algebraMap R (Localization.AtPrime (Ideal.span {ϖ}))) (Ideal.span {ϖ}) =
        Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span {ϖ})) ϖ} :=
      (Ideal.map_span (algebraMap R (Localization.AtPrime (Ideal.span {ϖ}))) {ϖ}).trans
        (congrArg Ideal.span (Set.image_singleton))
    exact h.symm.trans h2
  have hne : algebraMap R (Localization.AtPrime (Ideal.span {ϖ})) ϖ ≠ 0 := by
    intro h
    exact h0 ((IsLocalization.injective (Localization.AtPrime (Ideal.span {ϖ}))
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {ϖ}))) (h.trans (map_zero _).symm))
  have hnf : ¬ IsField (Localization.AtPrime (Ideal.span {ϖ})) := by
    intro hf
    have := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    rw [hmax, Ideal.span_singleton_eq_bot] at this
    exact hne this
  have hpr : (maximalIdeal (Localization.AtPrime (Ideal.span {ϖ}))).IsPrincipal := ⟨⟨_, hmax⟩⟩
  haveI : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {ϖ})) :=
    ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).mpr hpr
  exact ⟨inferInstance, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax⟩

end WeilConjectures.Etale
end

end
