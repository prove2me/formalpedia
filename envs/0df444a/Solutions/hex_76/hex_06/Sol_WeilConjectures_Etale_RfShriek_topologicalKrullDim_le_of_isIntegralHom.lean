-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.topologicalKrullDim_le_of_isIntegralHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:18.07644+00:00
-- url     : https://prove2.me/submissions/9b76b3b4-371a-4b11-ba01-82bbfe3bc9ad

import Mathlib
import Theorems.hex_5d.hex_a5.Thm_WeilConjectures_Etale_RfShriek_eq_of_specializes_of_isIntegralHom
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.topologicalKrullDim_le_of_isIntegralHom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An integral morphism does not raise dimension -/
theorem _root_.solution {X Y : Scheme.{0}} (g : Y ⟶ X) [IsIntegralHom g] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  refine Order.krullDim_le_of_strictMono g.base ?_
  intro a b hab
  have h1 : b ⤳ a := hab.le
  have h2 : g.base a ≤ g.base b := h1.map g.continuous
  refine lt_iff_le_not_ge.2 ⟨h2, fun h3 ↦ ?_⟩
  have h4 : g.base b ⤳ g.base a := h2
  have heq : g.base b = g.base a := (h4.antisymm h3).eq
  have hba := eq_of_specializes_of_isIntegralHom g h1 heq
  subst hba
  exact lt_irrefl _ hab

end WeilConjectures.Etale.RfShriek
end

end
