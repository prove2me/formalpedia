-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.topologicalKrullDim_nu_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:31:26.617866+00:00
-- url     : https://prove2.me/submissions/cc8450eb-bcb1-4756-860b-59eee6768073

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Theorems.hex_76.hex_06.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_le_of_isIntegralHom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.topologicalKrullDim_nu_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

/-- The normalization of the smooth locus does not increase dimension -/
theorem _root_.solution :
    topologicalKrullDim (c.smoothLocus.ι).normalization ≤ topologicalKrullDim Z :=
  RfShriek.topologicalKrullDim_le_of_isIntegralHom (nu c)

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
