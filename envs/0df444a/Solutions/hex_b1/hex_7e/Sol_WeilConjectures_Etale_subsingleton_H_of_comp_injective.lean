-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H_of_comp_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:47.636538+00:00
-- url     : https://prove2.me/submissions/10c53f0c-51f7-43e9-951c-3cbf49b22749

import Mathlib
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H_of_comp_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Vanishing through an injective pullback -/
theorem _root_.solution {X Y Z : Scheme.{0}} (u : Z ⟶ Y) (w : Y ⟶ X)
    (Λ : Ab.{1}) (q : ℕ) (hinj : Function.Injective (pullbackH (u ≫ w) Λ q))
    (hY : Subsingleton (SmallEtaleCohomology Y (const Y Λ) q)) :
    Subsingleton (SmallEtaleCohomology X (const X Λ) q) := by
  exact ⟨fun x y ↦ hinj (by
    rw [pullbackH_comp, pullbackH_comp, Subsingleton.elim (pullbackH w Λ q x) (pullbackH w Λ q y)])⟩

end WeilConjectures.Etale
end

end
