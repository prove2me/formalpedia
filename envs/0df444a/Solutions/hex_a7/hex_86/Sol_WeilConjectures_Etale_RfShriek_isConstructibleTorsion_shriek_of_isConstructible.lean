-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.isConstructibleTorsion_shriek_of_isConstructible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:01:06.471948+00:00
-- url     : https://prove2.me/submissions/10d67f37-0edc-4ce0-929d-08018ca4313b

import Mathlib
import Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc
import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_2e.hex_62.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy1
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.isConstructibleTorsion_shriek_of_isConstructible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

open WeilConjectures.TraceFormula

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Extension by zero along an open immersion preserves constructibility -/
theorem _root_.solution {U X : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsNoetherian X] {F : SmallEtaleAbelianSheaf U}
    (hF : IsConstructibleTorsion F) : IsConstructibleTorsion ((shriek j).obj F) := by

  let V := j.opensRange
  let e := j.isoOpensRange
  have h1 : IsConstructibleTorsion ((smallEtalePushforward e.hom).obj F) :=
    Finiteness.isConstructibleTorsion_pushforward_finite Finiteness.radicialPushforwardHyp
      Finiteness.genericSepFactorHyp e.hom hF
  have h2 : IsConstructibleTorsion ((shriek e.hom).obj F) :=
    (isConstructibleTorsion_iso ((ModEll.PNHc.pushforwardIsoShriek e).app F)).mp h1
  have h3 := CurveTrace.CoefficientComplex.shriek_constructible_general V _ h2
  exact (isConstructibleTorsion_iso (((shriekCompIso e.hom V.ι).app F).symm ≪≫
    (Additivity.shriekEqIso (j.isoOpensRange_hom_ι)).app F)).mp h3

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek
end

end
