-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_etale_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:42.591605+00:00
-- url     : https://prove2.me/submissions/70b838c8-f3e1-4ad9-a760-1916802f631b

import Mathlib
import Theorems.hex_ca.hex_1c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_formallyEtale_away_of_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_etale_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

/-- An étale model of a finite separable extension over a Dedekind domain -/
theorem _root_.solution (B L L' : Type) [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra B L] [IsFractionRing B L] [Field L'] [Algebra L L'] [Algebra B L']
    [IsScalarTower B L L'] [FiniteDimensional L L'] [Algebra.IsSeparable L L'] :
    ∃ (B'' : Type) (_ : CommRing B'') (_ : IsDomain B'') (_ : Algebra B B'')
      (_ : Algebra.Etale B B'') (_ : Algebra B'' L') (_ : IsScalarTower B B'' L'),
      IsFractionRing B'' L' := by
  let C := integralClosure B L'
  have hfin : Module.Finite B C := IsIntegralClosure.finite B L L' C
  have hfr : IsFractionRing C L' := IsIntegralClosure.isFractionRing_of_finite_extension B L L' C
  have : Algebra.IsIntegral B C := ⟨fun x ↦ IsIntegralClosure.isIntegral B L' x⟩
  have : IsNoetherianRing C := IsIntegralClosure.isNoetherianRing B L L' C
  have : Algebra.FinitePresentation B C := Algebra.FinitePresentation.of_finiteType.mp inferInstance

  have hgen : ∀ (P : Ideal C) [P.IsPrime], P.comap (algebraMap B C) = ⊥ →
      Algebra.IsEtaleAt B P := by
    intro P _ hP
    obtain rfl : P = ⊥ := Ideal.eq_bot_of_comap_eq_bot hP
    have : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
    have : Algebra.FormallyEtale L L' := Algebra.FormallyEtale.of_isSeparable L L'
    have : Algebra.FormallyEtale B L' := Algebra.FormallyEtale.comp B L L'
    have hM : nonZeroDivisors C = (⊥ : Ideal C).primeCompl := by
      ext x
      simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    have : IsFractionRing C (Localization.AtPrime (⊥ : Ideal C)) := by
      unfold IsFractionRing
      rw [hM]
      infer_instance
    let e : Localization.AtPrime (⊥ : Ideal C) ≃ₐ[C] L' :=
      IsLocalization.algEquiv (nonZeroDivisors C) _ _
    exact Algebra.FormallyEtale.of_equiv (e.restrictScalars B).symm
  obtain ⟨s, hs, hsE, -⟩ := exists_formallyEtale_away_of_fibre (R := B) (C := C) ⊥ hgen 1
    (by simp)
  have hs0 : s ≠ 0 := hs
  let B'' := Localization.Away (algebraMap B C s)
  have hsC : algebraMap B C s ≠ 0 := by
    intro h
    have h1 : algebraMap B L' s = 0 := by
      rw [IsScalarTower.algebraMap_apply B C L', h, map_zero]
    rw [IsScalarTower.algebraMap_apply B L L'] at h1
    have h2 : algebraMap B L s = 0 := (map_eq_zero_iff _ (algebraMap L L').injective).1 h1
    exact hs0 ((map_eq_zero_iff _ (IsFractionRing.injective B L)).1 h2)
  have : IsDomain B'' := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hsC)
  have : Algebra.FinitePresentation B B'' :=
    Algebra.FinitePresentation.trans B C B''
  have hetale : Algebra.Etale B B'' := ⟨hsE, inferInstance⟩
  let _ : Algebra B'' L' := (IsLocalization.lift (M := Submonoid.powers (algebraMap B C s))
    (S := B'') (g := algebraMap C L') (by
      rintro ⟨_, n, rfl⟩
      exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective C L')).2
        (pow_ne_zero n hsC))).map (RingHom.id L'))).toAlgebra
  have hCB : IsScalarTower C B'' L' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap C L' x = IsLocalization.lift _ (algebraMap C B'' x)
    rw [IsLocalization.lift_eq]
  have hBB : IsScalarTower B B'' L' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply B C B'', ← IsScalarTower.algebraMap_apply C B'' L',
      ← IsScalarTower.algebraMap_apply B C L']
  have : IsFractionRing B'' L' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (algebraMap B C s)) B'' L'
  exact ⟨B'', inferInstance, inferInstance, inferInstance, hetale, inferInstance, hBB, this⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
