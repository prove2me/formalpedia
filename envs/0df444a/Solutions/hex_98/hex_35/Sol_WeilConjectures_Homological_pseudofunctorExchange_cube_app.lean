-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_cube_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:36:02.895806+00:00
-- url     : https://prove2.me/submissions/9ae7aff8-3ee4-4321-b15c-e5a5a12ca892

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
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_cube_app`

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

/-- Exchange isomorphisms of a pseudofunctor on a cube, componentwise -/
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
    (wR : vP ≫ r = r' ≫ vV) (wV : b' ≫ v = vV ≫ b) (wP : a' ≫ vX = vP ≫ a) (K : D P') :
    ((c vX g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wG) ≫ (c g' v).hom).app ((P a').obj K) ≫
        (P v).map (((c a' g').inv ≫ eqToHom (congrArg (fun m ↦ P m) wH') ≫ (c r' b').hom).app K) ≫
        ((c b' v).inv ≫ eqToHom (congrArg (fun m ↦ P m) wV) ≫ (c vV b).hom).app ((P r').obj K) =
      (P g).map (((c a' vX).inv ≫ eqToHom (congrArg (fun m ↦ P m) wP) ≫ (c vP a).hom).app K) ≫
        ((c a g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wH) ≫ (c r b).hom).app ((P vP).obj K) ≫
        (P b).map (((c vP r).inv ≫ eqToHom (congrArg (fun m ↦ P m) wR) ≫ (c r' vV).hom).app K) := by
  have w₁ : (a' ≫ vX) ≫ g = r' ≫ (b' ≫ v) := by
    rw [Category.assoc, wG, ← Category.assoc, wH', Category.assoc]
  have w₂ : (vP ≫ a) ≫ g = r' ≫ (vV ≫ b) := by
    rw [Category.assoc, wH, ← Category.assoc, wR, Category.assoc]
  have h1 := pseudofunctorExchange_hcomp_app hc wG wH' w₁ K
  have h2 := pseudofunctorExchange_hcomp_app hc wH wR w₂ K
  have htl : ∀ {X Y Z : S} {u u' : X ⟶ Y} (e : u = u') (q : Y ⟶ Z) (K : D X),
      (P q).map ((eqToHom (congrArg (fun m ↦ P m) e)).app K) ≫ (c u' q).inv.app K =
        (c u q).inv.app K ≫ (eqToHom (congrArg (fun m ↦ P m) (congrArg (· ≫ q) e))).app K := by
    intro X Y Z u u' e q K
    subst e; simp
  have htr : ∀ {X Y Z : S} (r : X ⟶ Y) {t t' : Y ⟶ Z} (e : t = t') (K : D X),
      (c r t).hom.app K ≫ (eqToHom (congrArg (fun m ↦ P m) e)).app ((P r).obj K) =
        (eqToHom (congrArg (fun m ↦ P m) (congrArg (r ≫ ·) e))).app K ≫ (c r t').hom.app K := by
    intro X Y Z r t t' e K
    subst e; simp
  rw [← cancel_epi ((P g).map ((c a' vX).hom.app K))]
  simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc] at h1 h2 ⊢
  rw [reassoc_of% h1, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, h2]
  rw [← cancel_mono ((c vV b).inv.app ((P r').obj K))]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [htr r' wV K, reassoc_of% (htl wP g K)]
  simp only [eqToHom_app, eqToHom_trans_assoc]
  erw [Category.comp_id]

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
