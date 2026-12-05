-- Prove2me | solution 1 for WeilConjectures.Etale.ordAt_idChart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:08.734085+00:00
-- url     : https://prove2.me/submissions/71be6ae3-1114-4c22-b6b2-126c01806fbe

import Mathlib
import Definitions.hex_c2.hex_d0.Def_WeilConjectures_Etale_CurveGlobal
import Theorems.hex_14.hex_a6.Thm_WeilConjectures_Etale_valuation_eq_adicValuation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ordAt_idChart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

variable [IsSepClosed k]

/-- The order of a function at a rational point of a smooth curve is the valuation of the corresponding place -/
theorem _root_.solution (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk (x.1 (default : Spec (CommRingCat.of k)))) X.functionField).range =
        v.toValuationSubring.toSubring →
      ∀ f : X.functionField,
        (idChart c hU).ordAt (curveLiftPt c x hU hx).1 (algebraMap X.functionField (idChart c hU).L f) =
          v.ord f := by
  letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  intro v hv f
  have hq : (hU.primeIdealOf ⟨_, hx⟩).asIdeal ≠ ⊥ := by
    rw [← ptIdeal_curveLiftPt c x hU hx]
    exact (idChart c hU).ptIdeal_ne_bot (curveLiftPt c x hU hx)
  have := isDedekindDomain_affine c hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  rw [(idChart c hU).ordAt_eq _ ⟨_, (hU.primeIdealOf ⟨_, hx⟩).isPrime, hq⟩
      (ptIdeal_curveLiftPt c x hU hx).symm]
  letI iA : Algebra Γ(X, U) (idChart c hU).L := Curve.rightAlg (B := (idChart c hU).B)
  haveI : IsFractionRing Γ(X, U) (idChart c hU).L :=
    Curve.isFractionRing_genericFibre Γ(X, (idChart c hU).U) (idChart c hU).B X.functionField
  have hσ : ∀ r : Γ(X, U), algebraMap X.functionField (idChart c hU).L
      (algebraMap Γ(X, U) X.functionField r) = algebraMap Γ(X, U) (idChart c hU).L r :=
    fun r ↦ (idChart c hU).algebraMap_functionField r
  have := Curve.valuation_map_of_comp (R := Γ(X, U))
    ⟨_, (hU.primeIdealOf ⟨_, hx⟩).isPrime, hq⟩ (algebraMap X.functionField (idChart c hU).L) hσ f
  erw [this, valuation_eq_adicValuation c hU _ hx hq v hv f]
  rfl

end WeilConjectures.Etale
end

end
