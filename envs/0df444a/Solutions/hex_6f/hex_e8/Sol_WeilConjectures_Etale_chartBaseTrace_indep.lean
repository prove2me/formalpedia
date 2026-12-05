-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTrace_indep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:30:46.900204+00:00
-- url     : https://prove2.me/submissions/b092efa4-09c2-494e-88fd-0110bd19deef

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy
import Theorems.hex_ba.hex_7a.Thm_WeilConjectures_Etale_relativeChartAt_indep

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTrace_indep`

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

/-- The chart base trace does not depend on the chart datum -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)] (ι : W ⟶ U) [IsOpenImmersion ι]
    (D D' : ChartDatum K d j p ι) (ν : ℕ) :
    chartBaseTrace ℓ hℓ d j p hp ι D ν = chartBaseTrace ℓ hℓ d j p hp ι D' ν := by
  have : TopologicalSpace.NoetherianSpace W := D.noeth
  have : SmoothOfRelativeDimension d (ι ≫ j ≫ p) := by
    have h0 : SmoothOfRelativeDimension (0 + d) (ι ≫ j ≫ p) := inferInstance
    rwa [zero_add] at h0
  have e := relativeChartAt_indep ℓ hℓ K d D.u D'.u D.hu D'.hu D.a D.ha D'.a D'.ha
    (relativePolynomialModel K K d) (relativePolynomialModel K K d)
    (relativePolynomialModel_locallyProjective K K d) (relativePolynomialModel_locallyProjective K K d)
    (canonicalModel j p ι) hp
  simp only [chartBaseTrace, chartBaseLevels, modelTraceLevels]
  rw [e]

end WeilConjectures.Etale
end

end
