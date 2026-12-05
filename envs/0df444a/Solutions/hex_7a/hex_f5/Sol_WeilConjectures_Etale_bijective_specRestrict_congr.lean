-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_specRestrict_congr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:23.919876+00:00
-- url     : https://prove2.me/submissions/a4a0f7ff-ed4f-4806-ad78-29cdfe9dae2d

import Mathlib
import Theorems.hex_e5.hex_e3.Thm_WeilConjectures_Etale_bijective_comp_commRingCat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_specRestrict_congr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Bijectivity of $R\to\Gamma(O)$ transported along equal opens -/
theorem _root_.solution {R : CommRingCat.{0}} {O O' : (Spec R).Opens} (hO : O = O')
    (h : Function.Bijective ((Spec R).presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op)) :
    Function.Bijective ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  exact bijective_comp_commRingCat _ _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv) h

end WeilConjectures.Etale
end

end
