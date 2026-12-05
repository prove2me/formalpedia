-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.boundary_generic_points_finite_and_codim_one_valuation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:20.927419+00:00
-- url     : https://prove2.me/submissions/fe424838-6349-4179-a984-5a53e0339aaf

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.boundary_generic_points_finite_and_codim_one_valuation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open AlgebraicGeometry TopologicalSpace Order
open scoped WithZero

namespace AlgebraicGeometry.Scheme

/-- Boundary components of an open in a normal noetherian integral scheme -/
theorem _root_.solution
    (X : Scheme.{u}) [hNoethX : IsNoetherian X] [hIntegralX : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) :
    (genericPoints ↥((U : Set X)ᶜ)).Finite ∧
    ∀ z : ↥((U : Set X)ᶜ), z ∈ genericPoints ↥((U : Set X)ᶜ) →
      ringKrullDim (X.presheaf.stalk z.1) = 1 →
      ∃ hDVR : IsDiscreteValuationRing (X.presheaf.stalk z.1),
        letI valuationRing : IsDiscreteValuationRing (X.presheaf.stalk z.1) := hDVR
        ∃ v : Valuation X.functionField ℤᵐ⁰,
          Valuation.IsRankOneDiscrete v ∧
          ∀ f : X.functionField, v f ≤ 1 ↔
            ∃ a : X.presheaf.stalk z.1,
              algebraMap (X.presheaf.stalk z.1) X.functionField a = f := by
  constructor
  · exact genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  · intro z hz hdim
    let T := X.presheaf.stalk z.1
    letI normalT : IsIntegrallyClosed T := hNormal z.1
    have hnotField : ¬ IsField T := by
      intro hf
      have hzero : ringKrullDim T = 0 := ringKrullDim_eq_zero_of_isField hf
      rw [hdim] at hzero
      exact one_ne_zero hzero
    letI dimensionLE : Ring.KrullDimLE 1 T := Ring.krullDimLE_iff.mpr hdim.le
    have hmaxNe : IsLocalRing.maximalIdeal T ≠ ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnotField
    have hunique : ∃! P : Ideal T, P ≠ ⊥ ∧ P.IsPrime := by
      refine ⟨IsLocalRing.maximalIdeal T, ⟨hmaxNe, (IsLocalRing.maximalIdeal.isMaximal T).isPrime⟩, ?_⟩
      intro P hP
      exact IsLocalRing.eq_maximalIdeal
        ((Ring.krullDimLE_one_iff_of_noZeroDivisors.mp dimensionLE) P hP.1 hP.2)
    letI dvrT : IsDiscreteValuationRing T :=
      ((IsDiscreteValuationRing.TFAE T hnotField).out 0 3).mpr
        (⟨normalT, hunique⟩ : IsIntegrallyClosed T ∧ ∃! P : Ideal T, P ≠ ⊥ ∧ P.IsPrime)
    refine ⟨dvrT, (IsDiscreteValuationRing.maximalIdeal T).valuation X.functionField, ?_, ?_⟩
    · exact IsDiscreteValuationRing.isRankOneDiscrete T X.functionField
    · intro f
      constructor
      · exact IsDiscreteValuationRing.exists_lift_of_le_one
      · rintro ⟨a, rfl⟩
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a

end AlgebraicGeometry.Scheme
end

end
