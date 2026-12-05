-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.openFiniteConstTrace_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:17.165595+00:00
-- url     : https://prove2.me/submissions/a0d7a77a-6b32-41b8-bb5c-d260fcbf9a88

import Mathlib
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.openFiniteConstTrace_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Unfolding of the finite constant trace -/
theorem _root_.solution {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (A : Ab.{1}) :
    openFiniteConstTrace j p A =
      (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (supportedTrace j p).app (const Y A) := rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end
