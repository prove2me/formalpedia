-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_vcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:36:04.870333+00:00
-- url     : https://prove2.me/submissions/5679d210-68f7-4770-8d27-2d96aaefe57a

import Mathlib
import Theorems.hex_ac.hex_64.Thm_WeilConjectures_Homological_pseudofunctor_transport_left
import Theorems.hex_89.hex_a3.Thm_WeilConjectures_Homological_pseudofunctor_transport_right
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
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_vcomp_app`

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

variable {P c}

/-- Exchange isomorphisms of a pseudofunctor and vertical pasting, componentwise -/
theorem _root_.solution
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {X' X Y' Y Z' Z : S} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
    {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}
    (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g) (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g)
    (K : D X') :
    (c r q).hom.app ((P gX).obj K) ≫
        (P q).map (((c gX r).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c r' gY).hom).app K) ≫
        ((c gY q).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c q' g).hom).app ((P r').obj K) =
      ((c gX (r ≫ q)).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c (r' ≫ q') g).hom).app K ≫
        (P g).map ((c r' q').hom.app K) := by
  have hca : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) (K : D X),
      (c (r ≫ q) p).hom.app K ≫ (P p).map ((c r q).hom.app K) =
        (eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p))).app K ≫
          (c r (q ≫ p)).hom.app K ≫ (c q p).hom.app ((P r).obj K) := by
    intro X Y Z W r q p K
    simpa using congrArg (fun α ↦ α.app K) (hc r q p)
  have h1 : (c gX (r ≫ q)).hom.app K ≫ (c r q).hom.app ((P gX).obj K) =
      (eqToHom (congrArg (fun m ↦ P m) (Category.assoc gX r q).symm)).app K ≫
        (c (gX ≫ r) q).hom.app K ≫ (P q).map ((c gX r).hom.app K) := by
    rw [hca]; simp
  simp only [NatTrans.comp_app, Category.assoc]
  rw [← cancel_epi ((c gX (r ≫ q)).hom.app K), Iso.hom_inv_id_app_assoc, reassoc_of% h1,
    ← (P q).map_comp_assoc ((c gX r).hom.app K), Iso.hom_inv_id_app_assoc,
    (P q).map_comp_assoc ((eqToHom (congrArg (fun m ↦ P m) w₁)).app K),
    reassoc_of% (pseudofunctor_transport_left P c w₁ q K), reassoc_of% (hca r' gY q K),
    Iso.hom_inv_id_app_assoc, reassoc_of% (pseudofunctor_transport_right P c r' w₂ K),
    hca r' q' g K]
  simp only [eqToHom_app, eqToHom_trans_assoc]

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

end WeilConjectures.Etale
end

end
