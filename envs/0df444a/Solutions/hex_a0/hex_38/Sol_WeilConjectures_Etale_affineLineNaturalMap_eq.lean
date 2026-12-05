-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineNaturalMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:01.547032+00:00
-- url     : https://prove2.me/submissions/3bae5a65-3205-41a5-81de-8697505f0ac3

import Mathlib
import Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineNaturalMap_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The natural map $R^2f'_!\to R^2f_*$ is $R^2\pi_*$ of the counit -/
theorem _root_.solution (A : Type) [CommRing A] (M : Ab.{1}) :
    affineLineNaturalMap A M = (higherDirectImage (P1.π A) 2).map (etaleAug (P1.ιU A) M) := by
  rfl

end WeilConjectures.Etale
end

end
