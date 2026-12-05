-- Prove2me | solution 1 for WeilConjectures.Etale.modelTraceLevels_isIso_of_relativeChartAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:41.374694+00:00
-- url     : https://prove2.me/submissions/3e5456b9-1aef-4083-a315-ca0384c54fe8

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.modelTraceLevels_isIso_of_relativeChartAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- From the relative chart trace over the base field to the model trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {W : Scheme.{0}} {f : W ⟶ Spec (.of K)} (c : Model f)
    (hc : LocallyProjective K c.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ)
    (h : IsIso ((relativeChartAt ℓ hℓ K d u a ha (relativePolynomialModel K K d)
      (relativePolynomialModel_locallyProjective K K d) hu c hc).app ν)) :
    IsIso ((modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν) := by
  dsimp only [modelTraceLevels]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end WeilConjectures.Etale
end

end
