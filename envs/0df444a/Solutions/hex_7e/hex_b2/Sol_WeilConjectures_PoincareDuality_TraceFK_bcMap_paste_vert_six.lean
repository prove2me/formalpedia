-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bcMap_paste_vert_six
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:53.592032+00:00
-- url     : https://prove2.me/submissions/12065dc9-356c-46ea-9206-cb53a09de7c9

import Mathlib
import Theorems.hex_59.hex_96.Thm_WeilConjectures_PoincareDuality_TraceFK_bcTheta_paste_vert_six
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bcMap_paste_vert_six`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward
local notation "PB" => smallEtalePullback
local notation "PC" => smallEtalePushforwardComp
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {P P' Y Y' S S' : Scheme.{0}}
    {i : P' ⟶ P} {p : P ⟶ Y} {p' : P' ⟶ Y'} {v : Y' ⟶ Y}
    {r : Y ⟶ S} {r' : Y' ⟶ S'} {g : S' ⟶ S}
    (hP : IsPullback i p' p v) (hR : IsPullback v r' r g)

/-- Base change maps paste vertically -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf P) :
    (PB g).map ((PC p r).hom.app F) ≫
        (bcMap (hP.paste_vert hR)).app F =
      (bcMap hR).app ((PF p).obj F) ≫
        (PF r').map ((bcMap hP).app F) ≫
        (PC p' r').hom.app ((PB i).obj F) := by
  have nu := (adj g).unit.naturality ((PC p r).hom.app F)
  have nC := (PC p r).hom.naturality ((adj i).unit.app F)
  have nθ := (bcTheta hR).naturality ((bcMap hP).app F)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj]
    at nu nC nθ
  apply ((adj g).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, Functor.id_obj, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [← reassoc_of% nu,
    ← bcMap_transpose (hP.paste_vert hR) F,
    ← reassoc_of% nC]
  rw [bcTheta_paste_vert_six hP hR ((PB i).obj F)]
  rw [← CategoryTheory.Functor.map_comp_assoc,
    bcMap_transpose hP F, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% nθ,
    reassoc_of% (bcMap_transpose hR ((PF p).obj F))]

end WeilConjectures.PoincareDuality.TraceFK
end

end
