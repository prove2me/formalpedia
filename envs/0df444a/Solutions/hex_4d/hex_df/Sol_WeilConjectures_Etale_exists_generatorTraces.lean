-- Prove2me | solution 1 for WeilConjectures.Etale.exists_generatorTraces
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:04:58.91775+00:00
-- url     : https://prove2.me/submissions/9ab5c86c-f3b4-4ad9-b53a-b86537eab32b

import Mathlib
import Theorems.hex_9f.hex_43.Thm_WeilConjectures_Etale_generatorTrace_connected_pos
import Theorems.hex_dc.hex_1e.Thm_WeilConjectures_Etale_generatorTrace_connected_zero
import Theorems.hex_02.hex_07.Thm_WeilConjectures_Etale_generatorTraces_of_charts

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_generatorTraces`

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

/-- Existence of the generator traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)] :
    ∃ T : GeneratorTraces ℓ j d, ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι)
      (ν : ℕ), T.tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν := by
  obtain ⟨tr, htrans, hlev, hchart⟩ := generatorTraces_of_charts ℓ hℓ d j p hp
  refine ⟨⟨tr, htrans, hlev, ?_⟩, hchart⟩
  intro V a _ _ ν
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact generatorTrace_connected_zero ℓ hℓ j p hp tr hchart a ν
  · exact generatorTrace_connected_pos ℓ hℓ d hd j p hp tr htrans hchart a ν

end WeilConjectures.Etale
end

end
