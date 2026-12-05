-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_cube
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:38:11.125942+00:00
-- url     : https://prove2.me/submissions/dd162243-0186-408f-b4c4-b93abe86f7e3

import Mathlib
import Theorems.hex_98.hex_35.Thm_WeilConjectures_Homological_pseudofunctorExchange_cube_app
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
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_cube`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateCube

open TwoSquare

variable {CY CV CX CP CY' CV' CX' CP' : Type*}
  [Category* CY]
  [Category* CV]
  [Category* CX]
  [Category* CP]
  [Category* CY']
  [Category* CV']
  [Category* CX']
  [Category* CP']

end MateCube

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

/-- Exchange isomorphisms of a pseudofunctor on the faces of a cube -/
theorem _root_.solution
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {P' X' V' Y' P₀ X V Y : S} {a' : P' ⟶ X'} {g' : X' ⟶ Y'} {r' : P' ⟶ V'} {b' : V' ⟶ Y'}
    {a : P₀ ⟶ X} {g : X ⟶ Y} {r : P₀ ⟶ V} {b : V ⟶ Y}
    {vP : P' ⟶ P₀} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}
    (wH : a ≫ g = r ≫ b) (wH' : a' ≫ g' = r' ≫ b') (wG : vX ≫ g = g' ≫ v)
    (wR : vP ≫ r = r' ≫ vV) (wV : b' ≫ v = vV ≫ b) (wP : a' ≫ vX = vP ≫ a) :
    TwoSquare.whiskerBottom (T := P a' ⋙ P vX) (L := P r') (R := P g) (B := P b' ⋙ P v)
        (TwoSquare.hComp (T := P a') (L := P r') (R := P g') (B := P b') (T' := P vX) (R' := P g)
          (B' := P v)
          ((c a' g').inv ≫ eqToHom (congrArg (fun m ↦ P m) wH') ≫ (c r' b').hom)
          ((c vX g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wG) ≫ (c g' v).hom))
        ((c b' v).inv ≫ eqToHom (congrArg (fun m ↦ P m) wV) ≫ (c vV b).hom) =
      TwoSquare.whiskerTop (T := P a' ⋙ P vX) (L := P r') (R := P g) (B := P vV ⋙ P b)
        (TwoSquare.hComp (T := P vP) (L := P r') (R := P r) (B := P vV) (T' := P a) (R' := P g)
          (B' := P b)
          ((c vP r).inv ≫ eqToHom (congrArg (fun m ↦ P m) wR) ≫ (c r' vV).hom)
          ((c a g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wH) ≫ (c r b).hom))
        ((c a' vX).inv ≫ eqToHom (congrArg (fun m ↦ P m) wP) ≫ (c vP a).hom) := by
  ext K
  simpa [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp] using
    pseudofunctorExchange_cube_app hc wH wH' wG wR wV wP K

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {P X V Y P' X' V' Y' : Scheme.{0}} {jP : P ⟶ X} [IsOpenImmersion jP] {r : P ⟶ V}
  {g : X ⟶ Y} {jV : V ⟶ Y} [IsOpenImmersion jV] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {r' : P' ⟶ V'} {g' : X' ⟶ Y'} {jV' : V' ⟶ Y'} [IsOpenImmersion jV']
  {vP : P' ⟶ P} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}

end WeilConjectures.Etale
end

end
