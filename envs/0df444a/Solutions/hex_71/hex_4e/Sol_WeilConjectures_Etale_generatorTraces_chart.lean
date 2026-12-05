-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTraces_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:12:24.009742+00:00
-- url     : https://prove2.me/submissions/60670dea-1db4-4ab4-b63a-5da341e6fd4c

import Mathlib
import Definitions.hex_76.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTraces_chart`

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

/-- The generator traces satisfy the chart characterization -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι]
    (D : ChartDatum K d j p ι) (ν : ℕ) :
    (generatorTraces ℓ hℓ j p hp d).tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν := by
  unfold generatorTraces
  exact Classical.choose_spec (exists_generatorTraces ℓ hℓ d j p hp) ι D ν

end WeilConjectures.Etale
end

end
