-- Prove2me | solution 1 for WeilConjectures.Etale.locallyProjective_of_finite_to_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:53.410699+00:00
-- url     : https://prove2.me/submissions/7684e890-c440-4672-a650-9b93f2ed4f8a

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.locallyProjective_of_finite_to_P1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective PN)
open WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A finite morphism to $\mathbb P^1_K$ is locally projective -/
theorem _root_.solution {K : Type} [Field K] {P : Scheme.{0}} (p : P ⟶ P1 K)
    [IsFinite p] : LocallyProjective K p := by
  intro s
  obtain ⟨A, _, _, _, u, hu, hs⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (_ : Algebra.FiniteType K A) (u : Spec (.of A) ⟶ P1 K), IsOpenImmersion u ∧ s ∈ Set.range u := by
    rcases P1.mem_range K s with hs | hs
    · exact ⟨Polynomial K, inferInstance, inferInstance, inferInstance, P1.ιU K, inferInstance, hs⟩
    · exact ⟨Polynomial K, inferInstance, inferInstance, inferInstance, P1.ιV K, inferInstance, hs⟩
  let v := pullback.fst u p
  have : IsFinite v := inferInstanceAs (IsFinite (pullback.fst u p))
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsIso (PN.toSpec A 0) := by rw [PN.toSpec_eq_π]; infer_instance
  obtain ⟨m, i, hi, hv⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of A))) v 0 (inv (PN.toSpec A 0)) (IsIso.inv_hom_id _)
  exact ⟨A, inferInstance, inferInstance, inferInstance, u, hu, m, i, hi, hs,
    hv.trans (Category.comp_id v)⟩

end WeilConjectures.Etale
end

end
