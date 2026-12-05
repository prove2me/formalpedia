-- Prove2me | solution 1 for WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:54.171326+00:00
-- url     : https://prove2.me/submissions/8f605733-d463-4a42-a6e1-8e524259aeaf

import Mathlib
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Theorems.hex_10.hex_f8.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_succ_of_preservesHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.N18

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Vanish

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Higher direct images along a finite morphism vanish -/
theorem _root_.solution [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj G) :=
  isZero_higherDirectImage_succ_of_preservesHomology f G n

end Vanish

section BaseChange

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  [IsFinite f]

end BaseChange

end WeilConjectures.P1Proper.N18
end

end
