-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_one_conj_chartLineAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:06:32.837047+00:00
-- url     : https://prove2.me/submissions/cfbaa862-318e-4e89-9fb6-c4ff3851665f

import Mathlib
import Theorems.hex_1b.hex_66.Thm_WeilConjectures_Etale_relativeChartAt_conj_chartLineAt_core

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_one_conj_chartLineAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK


attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative chart trace in dimension one is conjugate to the line chart trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (w : X ⟶ Spec (.of (Polynomial R))) [Flat w] [LocallyOfFinitePresentation w] [LocallyQuasiFinite w]
    (aw : Model w) [IsFinite aw.p] (haw : LocallyProjective K aw.p)
    {x : X ⟶ Spec (.of R)} (hx : w ≫ (P1.ιU R ≫ P1.π R) = x) (c : Model x) (hc : LocallyProjective K c.p)
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 1) R))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u = w ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso R 0).hom)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))))
    (hC : LocallyProjective K C.p)
    (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) = x) (ν : ℕ) :
    ∃ (γ : (CurveTr.Dsh ℓ X ⋙ higher c (2 * 1)).obj ν ⟶ (CurveTr.Dsh ℓ X ⋙ higher c (2 * 1)).obj ν)
      (δ : (CurveTr.Dsh ℓ (Spec (.of R))).obj ν ⟶ (CurveTr.Dsh ℓ (Spec (.of R))).obj ν),
      IsIso γ ∧ IsIso δ ∧
        (relativeChartAt ℓ hℓ R 1 u a ha C hC hf c hc).app ν = γ ≫ (chartLineAt ℓ hℓ R w aw haw hx c hc).app ν ≫ δ := by
  exact relativeChartAt_conj_chartLineAt_core ℓ hℓ R w aw haw hx c hc 1 rfl _ HEq.rfl u hu a ha C hC hf ν

end WeilConjectures.Etale
end

end
