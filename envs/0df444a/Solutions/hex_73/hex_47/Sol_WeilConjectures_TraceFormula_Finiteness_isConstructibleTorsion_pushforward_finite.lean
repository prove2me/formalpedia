-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:25.757057+00:00
-- url     : https://prove2.me/submissions/d31658c2-ade6-4154-bf4b-9b24136f50a7

import Mathlib
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- Finite pushforward preserves constructible torsion sheaves -/
theorem _root_.solution (hrad : RadicialPushforwardHyp.{0})
    (hsep : GenericSepFactorHyp.{0}) {X Y : Scheme.{0}} [IsLocallyNoetherian X] (π : Y ⟶ X)
    [IsFinite π] {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) :=
  isConstructibleTorsion_pushforward_finite_univ hrad hsep π hG

end WeilConjectures.TraceFormula.Finiteness
end

end
