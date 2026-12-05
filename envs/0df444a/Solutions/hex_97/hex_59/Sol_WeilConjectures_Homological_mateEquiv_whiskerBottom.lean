-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_whiskerBottom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:12.476233+00:00
-- url     : https://prove2.me/submissions/3c7212f0-9977-4527-976c-9266047abc8d

import Mathlib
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
# Solution of `WeilConjectures.Homological.mateEquiv_whiskerBottom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateWhisker

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G G' : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- Mates commute with whiskering on the bottom -/
theorem _root_.solution (β : TwoSquare G L₁ L₂ H) (α : H ⟶ H') :
    mateEquiv adj₁ adj₂ (β.whiskerBottom α) = (mateEquiv adj₁ adj₂ β).whiskerLeft α := by
  ext d
  simp only [TwoSquare.whiskerBottom, TwoSquare.whiskerLeft, mateEquiv_apply, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp,
    Category.assoc]
  simp
  rw [← R₂.map_comp (α.app _), ← α.naturality, R₂.map_comp]

end MateWhisker

section MateVComp

open TwoSquare

variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*}
  [Category* A₁]
  [Category* A₂]
  [Category* B₁]
  [Category* B₂]
  [Category* C₁]
  [Category* C₂]

end MateVComp

section Pseudofunctor

universe u v w w'

variable {S : Type u}
  [Category.{v} S]
  {D : S → Type w}
  [∀ X, Category.{w'} (D X)]

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {X' X Y' Y Z' Z : Scheme.{0}}

end WeilConjectures.Etale
end

end
