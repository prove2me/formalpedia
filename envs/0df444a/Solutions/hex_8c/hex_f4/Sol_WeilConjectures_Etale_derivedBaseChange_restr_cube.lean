-- Prove2me | solution 1 for WeilConjectures.Etale.derivedBaseChange_restr_cube
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:28.361305+00:00
-- url     : https://prove2.me/submissions/a56fb6bc-b027-4ab6-aeb9-ffde2229264a

import Mathlib
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_75.hex_3a.Thm_WeilConjectures_Etale_restrBaseChangePlus_conjugate
import Theorems.hex_ae.hex_19.Thm_WeilConjectures_Homological_mateEquiv_cube_app
import Theorems.hex_78.hex_8b.Thm_WeilConjectures_Homological_pseudofunctorExchange_cube

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedBaseChange_restr_cube`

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

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso derivedPushOpenBaseChangeNatIso)

namespace WeilConjectures.Etale

open WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {P X V Y P' X' V' Y' : Scheme.{0}} {jP : P ⟶ X} [IsOpenImmersion jP] {r : P ⟶ V}
  {g : X ⟶ Y} {jV : V ⟶ Y} [IsOpenImmersion jV] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {r' : P' ⟶ V'} {g' : X' ⟶ Y'} {jV' : V' ⟶ Y'} [IsOpenImmersion jV']
  {vP : P' ⟶ P} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}

/-- Cube of base change maps for open restrictions and pushforwards -/
theorem _root_.solution (H : IsPullback jP r g jV) (H' : IsPullback jP' r' g' jV')
    (hV : IsPullback vV jV' jV v) (hP : IsPullback vP jP' jP vX) (wG : vX ≫ g = g' ≫ v)
    (wR : vP ≫ r = r' ≫ vV) (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (restrBaseChangePlus hV).hom.app ((derivedPush g).obj M) ≫
        (pullPlus (restr jV')).map ((derivedBaseChange wG).app M) ≫
        (derivedPushOpenBaseChangeNatIso jP' r' g' jV' H').hom.app ((derivedPull vX).obj M) =
      (derivedPull vV).map ((derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app M) ≫
        (derivedBaseChange wR).app ((pullPlus (restr jP)).obj M) ≫
        (derivedPush r').map ((restrBaseChangePlus hP).hom.app M) := by
  rw [derivedPushOpenBaseChangeNatIso_hom_eq, derivedPushOpenBaseChangeNatIso_hom_eq]
  refine mateEquiv_cube_app (restrDerivedAdj jV) (restrDerivedAdj jP) (restrDerivedAdj jV')
    (restrDerivedAdj jP') (derivedPullPushAdjunction v) (derivedPullPushAdjunction vV)
    (derivedPullPushAdjunction vX) (derivedPullPushAdjunction vP)
    (derivedPushExchange H.w).hom (derivedPushExchange H'.w).hom (derivedPushExchange wG).hom
    (derivedPushExchange wR).hom (derivedPushExchange hV.flip.w).hom
    (derivedPushExchange hP.flip.w).hom (restrBaseChangePlus hV).hom (restrBaseChangePlus hP).hom
    (restrBaseChangePlus_conjugate hV) (restrBaseChangePlus_conjugate hP) ?_ M
  rw [derivedPushExchange_hom_eq, derivedPushExchange_hom_eq, derivedPushExchange_hom_eq,
    derivedPushExchange_hom_eq, derivedPushExchange_hom_eq, derivedPushExchange_hom_eq]
  exact pseudofunctorExchange_cube (D := fun X ↦ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (P := fun m ↦ derivedPush m) (c := fun f g ↦ derivedPushCompositionNatIso f g)
    (fun r q p ↦ derivedPushCompositionNatIso_assoc r q p) H.w H'.w wG wR hV.flip.w hP.flip.w

end WeilConjectures.Etale
end

end
