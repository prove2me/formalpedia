-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_symm_iso_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:19.097271+00:00
-- url     : https://prove2.me/submissions/c754f656-8aea-44a7-a355-7e5346739c29

import Mathlib
import Theorems.hex_39.hex_95.Thm_WeilConjectures_Homological_mateEquiv_symm_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_symm_iso_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

/-- The mate of a square of identity-like functors -/
theorem _root_.solution {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {G : C ⥤ C} {H : D ⥤ D} (eG : G ≅ 𝟭 C) (eH : H ≅ 𝟭 D) (β : R ⋙ G ⟶ H ⋙ R)
    (hβ : ∀ N, β.app N = eG.hom.app (R.obj N) ≫ R.map (eH.inv.app N)) (M : C) :
    ((mateEquiv adj adj).symm β).app M ≫ eH.hom.app (L.obj M) = L.map (eG.hom.app M) := by
  rw [mateEquiv_symm_app, hβ]
  have c1 : L.map (R.map (eH.inv.app (L.obj M))) ≫ adj.counit.app (H.obj (L.obj M)) ≫
      eH.hom.app (L.obj M) = adj.counit.app (L.obj M) := by
    have := adj.counit.naturality (eH.inv.app (L.obj M))
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [reassoc_of% this, Iso.inv_hom_id_app]
    simp
  have n1 := eG.hom.naturality (adj.unit.app M)
  simp only [Functor.id_map] at n1
  simp only [Functor.map_comp, Category.assoc]
  rw [c1, ← Functor.map_comp_assoc]
  erw [n1]
  rw [Functor.map_comp, Category.assoc]
  erw [Adjunction.left_triangle_components]
  simp

end WeilConjectures.Homological
end

end
