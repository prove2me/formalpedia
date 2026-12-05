-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_preserves_all_colimits
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:44.230154+00:00
-- url     : https://prove2.me/submissions/df5cc295-5a5a-4973-87b5-b78044ed0001

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_preserves_all_colimits`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

/-- $j_!$ preserves colimits -/
theorem _root_.solution
    {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    PreservesColimitsOfSize.{v, w} (shriek j) := by
  exact (shriekAdj j).leftAdjoint_preservesColimits
end

end
