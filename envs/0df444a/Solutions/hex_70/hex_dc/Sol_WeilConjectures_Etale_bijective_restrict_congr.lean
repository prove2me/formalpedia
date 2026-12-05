-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_restrict_congr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:46.815352+00:00
-- url     : https://prove2.me/submissions/e138010e-e2e4-4545-abd5-5cbec7f36b0c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_restrict_congr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Bijectivity of restriction transported along equal opens -/
theorem _root_.solution {X : Scheme.{0}} {O O' : X.Opens} (hO : O = O')
    (h : Function.Bijective (X.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op)) :
    Function.Bijective (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO; exact h

end WeilConjectures.Etale
end

end
