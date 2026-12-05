-- Prove2me | solution 1 for WeilConjectures.Etale.indep_baseChange_abstract2
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:56.151145+00:00
-- url     : https://prove2.me/submissions/7b8b7797-ce76-438a-b659-8e49ec547ad0

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.indep_baseChange_abstract2`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem chainInd2 {C : Type*} [Category* C] {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (Vainv : Y₀ ⟶ Y₁) (Va : Y₁ ⟶ Y₀) (Vc : Y₁ ⟶ Y₂) (βk : Y₂ ⟶ Y₃) (βj : Y₀ ⟶ Y₄)
    (a'inv : Y₄ ⟶ Y₅) (a'h : Y₅ ⟶ Y₄) (βa : Y₁ ⟶ Y₅) (c' : Y₅ ⟶ Y₃)
    (hVa : Vainv ≫ Va = 𝟙 _) (hDa : a'h ≫ a'inv = 𝟙 _) (ga : Va ≫ βj = βa ≫ a'h)
    (gc : Vc ≫ βk = βa ≫ c') :
    Vainv ≫ Vc ≫ βk = βj ≫ a'inv ≫ c' := by
  rw [gc]
  calc Vainv ≫ βa ≫ c' = Vainv ≫ (βa ≫ a'h) ≫ a'inv ≫ c' := by
        rw [Category.assoc, reassoc_of% hDa]
    _ = _ := by rw [← ga, Category.assoc, reassoc_of% hVa]

/-- Abstract pasting lemma for the base change of change-of-model isomorphisms -/
theorem _root_.solution {D C₀ C₀' C C' : Type*} [Category* D] [Category* C₀]
    [Category* C₀'] [Category* C] [Category* C'] (E : D ⥤ C₀) (vXf : C₀ ⥤ C₀') (V : C ⥤ C')
    {Aj Ak Aa : C₀ ⥤ C} {Aj' Ak' Aa' : C₀' ⥤ C'}
    (I : E ⋙ Aj ≅ E ⋙ Ak) (I' : (E ⋙ vXf) ⋙ Aj' ≅ (E ⋙ vXf) ⋙ Ak')
    (a : E ⋙ Aa ≅ E ⋙ Aj) (c : E ⋙ Aa ≅ E ⋙ Ak)
    (a' : (E ⋙ vXf) ⋙ Aa' ≅ (E ⋙ vXf) ⋙ Aj') (c' : (E ⋙ vXf) ⋙ Aa' ≅ (E ⋙ vXf) ⋙ Ak')
    (hI : I = a.symm ≪≫ c) (hI' : I' = a'.symm ≪≫ c') (x : D)
    (βj : Aj ⋙ V ⟶ vXf ⋙ Aj') (βk : Ak ⋙ V ⟶ vXf ⋙ Ak') (βa : Aa ⋙ V ⟶ vXf ⋙ Aa')
    (ga : V.map (a.hom.app x) ≫ βj.app (E.obj x) = βa.app (E.obj x) ≫ a'.hom.app x)
    (gc : V.map (c.hom.app x) ≫ βk.app (E.obj x) = βa.app (E.obj x) ≫ c'.hom.app x) :
    V.map (I.hom.app x) ≫ βk.app (E.obj x) = βj.app (E.obj x) ≫ I'.hom.app x := by
  subst hI hI'
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, Iso.symm_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  refine chainInd2 _ _ _ _ _ _ _ _ _ ?_ (a'.hom_inv_id_app x) ga gc
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  exact CategoryTheory.Functor.map_id _ _

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P Q S X' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K))
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (p : P ⟶ S)
  [IsProper p]
  (k : X ⟶ Q)
  [IsOpenImmersion k]
  (q : Q ⟶ S)
  [IsProper q]
  [LocallyOfFiniteType (p ≫ w)]
  [LocallyOfFiniteType (q ≫ w)]
  [TopologicalSpace.NoetherianSpace X]
  (w' : S' ⟶ Spec (.of K))
  (j' : X' ⟶ P')
  [IsOpenImmersion j']
  (p' : P' ⟶ S')
  [IsProper p']
  (k' : X' ⟶ Q')
  [IsOpenImmersion k']
  (q' : Q' ⟶ S')
  [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')]
  [LocallyOfFiniteType (q' ≫ w')]
  [TopologicalSpace.NoetherianSpace X']
  {D : Type*}
  [Category* D]

end WeilConjectures.Etale
end

end
