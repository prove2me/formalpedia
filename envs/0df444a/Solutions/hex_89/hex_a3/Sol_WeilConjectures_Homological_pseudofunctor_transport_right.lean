-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctor_transport_right
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:17.054396+00:00
-- url     : https://prove2.me/submissions/aa747b19-1597-4ac6-be83-8abe381a309a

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
# Solution of `WeilConjectures.Homological.pseudofunctor_transport_right`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateWhisker

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]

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

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)

include c in

/-- Composition isomorphisms of a pseudofunctor and transport along an equality of the second map -/
theorem _root_.solution {X Y Z : S} (r : X ⟶ Y) {v v' : Y ⟶ Z} (h : v = v')
    (K : D X) :
    (c r v).hom.app K ≫ (eqToHom (congrArg (fun m ↦ P m) h)).app ((P r).obj K) =
      (eqToHom (congrArg (fun m ↦ P m) (congrArg (r ≫ ·) h))).app K ≫ (c r v').hom.app K := by
  subst h; simp

variable {P c}

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {X' X Y' Y Z' Z : Scheme.{0}}
  {r : X ⟶ Y}
  {g : Z' ⟶ Z}

end WeilConjectures.Etale
end

end
