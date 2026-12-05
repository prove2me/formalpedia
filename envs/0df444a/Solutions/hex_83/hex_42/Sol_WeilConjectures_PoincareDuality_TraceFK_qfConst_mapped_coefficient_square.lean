-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_mapped_coefficient_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:27.434168+00:00
-- url     : https://prove2.me/submissions/13217434-d926-4711-a9bc-337576ce8e6c

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_mapped_coefficient_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma pullbackCongr_constIso {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (M : Ab.{1}) :
    (pullbackCongr h).hom.app (const B M) ≫ (constIso g M).hom = (constIso f M).hom := by
  subst h
  simp [pullbackCongr]

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

lemma sqPullIso_hom : (sqPullIso i σ i₂ τ hsq).hom = (smallEtalePullbackComp τ i).inv ≫
    (pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom := rfl

lemma sqPullIso_hom_app_aux (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫
      ((pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom).app F := by
  rw [sqPullIso_hom]; rfl

lemma sqPullIso_hom_app (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫ (pullbackCongr hsq.symm).hom.app F ≫
      (smallEtalePullbackComp i₂ σ).hom.app F := by
  rw [sqPullIso_hom_app_aux, NatTrans.comp_app]

lemma sqPullIso_const (M : Ab.{1}) :
    (sqPullIso i σ i₂ τ hsq).hom.app (const X M) ≫ (smallEtalePullback i₂).map (constIso σ M).hom ≫
        (constIso i₂ M).hom =
      (smallEtalePullback τ).map (constIso i M).hom ≫ (constIso τ M).hom := by
  have h₁ : (smallEtalePullbackComp i₂ σ).hom.app (const X M) ≫
      (smallEtalePullback i₂).map (constIso σ M).hom ≫ (constIso i₂ M).hom =
        (constIso (i₂ ≫ σ) M).hom := by
    rw [← constIso_comp_hom σ i₂ M, Iso.hom_inv_id_app_assoc]
  rw [sqPullIso_hom_app, Category.assoc, Category.assoc, h₁, pullbackCongr_constIso hsq.symm M]
  exact constIso_comp_hom i τ M

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso sqPullIso_const)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

private theorem transport_const_square {C : Type*} [Category* C]
    {A B C₁ E F : C} (i : A ≅ B) (j : E ≅ F) (s : A ⟶ C₁) (u : C₁ ⟶ E)
    (v : B ⟶ F) (h : s ≫ u ≫ j.hom = i.hom ≫ v) :
    i.inv ≫ s ≫ u = v ≫ j.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The constant trace and coefficient maps -/
theorem _root_.solution {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (A : Ab.{1}) {D : Type*} [Category* D] (H : SmallEtaleAbelianSheaf P' ⥤ D) :
    let f := j ≫ p
    let f' := j' ≫ p'
    let k := (shriekCartesianIso j i u j' hJ).hom
    let s := (sqPullIso f v f' u (hJ.paste_vert hP).w.symm).hom.app (const Y A)
    H.map ((PB i).map ((shriek j).map (constIso f A).inv)) ≫
      H.map (k.app ((PB f).obj (const Y A)) ≫ (shriek j').map s) ≫
      H.map ((shriek j').map ((PB f').map (constIso v A).hom)) =
    H.map (k.app (const U A) ≫ (shriek j').map (constIso u A).hom) ≫
      H.map ((shriek j').map (constIso f' A).inv) := by
  intro f f' k s
  let S := const Y A
  let a := constIso f A
  let b := constIso v A
  let c := constIso u A
  let d := constIso f' A
  let J := shriek j
  let J' := shriek j'
  have hk : (PB i).map (J.map a.inv) ≫ k.app ((PB f).obj S) =
      k.app (const U A) ≫ J'.map ((PB u).map a.inv) :=
    k.naturality a.inv
  have hcoeff : (PB u).map a.inv ≫ s ≫ (PB f').map b.hom = c.hom ≫ d.inv :=
    transport_const_square ((PB u).mapIso a) d s ((PB f').map b.hom) c.hom
      (sqPullIso_const f v f' u (hJ.paste_vert hP).w.symm A)
  rw [← H.map_comp_assoc, ← H.map_comp, ← H.map_comp]
  apply congrArg (fun m ↦ H.map m)
  simp only [Category.assoc]
  rw [reassoc_of% hk, ← J'.map_comp, ← J'.map_comp, hcoeff]
  simp only [J'.map_comp, J', c, d]

end WeilConjectures.PoincareDuality.TraceFK
end

end
