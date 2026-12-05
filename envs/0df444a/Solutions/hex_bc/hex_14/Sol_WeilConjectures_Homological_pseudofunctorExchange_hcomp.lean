-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_hcomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:36:03.848152+00:00
-- url     : https://prove2.me/submissions/39998bdb-00d0-42a2-aa45-7552c4fbda7b

import Mathlib
import Theorems.hex_dd.hex_2c.Thm_WeilConjectures_Homological_pseudofunctorExchange_hcomp_app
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
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_hcomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateHComp

open TwoSquare

variable {CY CY' CY'' CX CX' CX'' : Type*}
  [Category* CY]
  [Category* CY']
  [Category* CY'']
  [Category* CX]
  [Category* CX']
  [Category* CX'']

end MateHComp

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

/-- Exchange isomorphisms of a pseudofunctor are compatible with horizontal pasting -/
theorem _root_.solution
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {Y'' Y' Y X'' X' X : S} {h' : Y'' ⟶ Y'} {g' : Y' ⟶ Y} {f'' : Y'' ⟶ X''} {f' : Y' ⟶ X'}
    {f : Y ⟶ X} {h : X'' ⟶ X'} {g : X' ⟶ X}
    (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) (w : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g)) :
    TwoSquare.whiskerBottom (T := P (h' ≫ g')) (L := P f'') (R := P f) (B := P (h ≫ g))
        ((c (h' ≫ g') f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c f'' (h ≫ g)).hom)
        (c h g).hom =
      TwoSquare.whiskerTop
        (TwoSquare.hComp (T := P h') (L := P f'') (R := P f') (B := P h) (T' := P g') (R' := P f)
          (B' := P g)
          ((c h' f').inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c f'' h).hom)
          ((c g' f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c f' g).hom))
        (c h' g').hom := by
  ext K
  simpa [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp] using
    (pseudofunctorExchange_hcomp_app hc w₁ w₂ w K).symm

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {Y'' Y' Y X'' X' X : Scheme.{0}} {h' : Y'' ⟶ Y'} {g' : Y' ⟶ Y} {f'' : Y'' ⟶ X''}
  {f' : Y' ⟶ X'} {f : Y ⟶ X} {h : X'' ⟶ X'} {g : X' ⟶ X}

end WeilConjectures.Etale
end

end
