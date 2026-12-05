-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekConstSourceIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:00:58.127153+00:00
-- url     : https://prove2.me/submissions/bd1777fa-a2bc-416e-9031-1eb07845bd54

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_6c.hex_5b.Def_WeilConjectures_PoincareDuality_TraceFKEtaleAugmentationAdjunctionCore
import Theorems.hex_54.hex_8e.Thm_WeilConjectures_Etale_etaleAug_baseChange_cartesian
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_c7.hex_0e.Thm_WeilConjectures_Etale_shriekCartesianIso_paste_vert

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekConstSourceIso_baseChange`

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

variable {Z X Y Z₂ : Scheme.{0}}
  (i : Z ⟶ X)
  (i₂ : Z₂ ⟶ Y)

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullbackEquivOfIso pullbackCongr pullbackCongr_constIso)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem etaleAug_pullbackEquiv_counit_app {U V : Scheme.{0}} (e : U ≅ V)
    (F : SmallEtaleAbelianSheaf V) :
    (pullbackEquivOfIso e).toAdjunction.counit.app F =
      ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
        pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V).hom.app F := by
  exact AugmentationAdjunction.equivalence_mk_counit_app
    (smallEtalePullback e.inv) (smallEtalePullback e.hom)
    ((smallEtalePullbackId U).symm ≪≫ pullbackCongr e.hom_inv_id.symm ≪≫
      smallEtalePullbackComp e.hom e.inv)
    ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
      pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V) F

theorem etaleAug_pullbackEquiv_const_counit {U V : Scheme.{0}} (e : U ≅ V)
    (M : Ab.{1}) :
    (pullbackEquivOfIso e).toAdjunction.counit.app (const V M) =
      (smallEtalePullback e.inv).map (constIso e.hom M).hom ≫ (constIso e.inv M).hom := by
  have hid : (constIso (𝟙 V) M).hom =
      (smallEtalePullbackId V).hom.app (const V M) := by
    rw [constIso, smallEtalePullbackConstantIso_id]
    rfl
  rw [etaleAug_pullbackEquiv_counit_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [← hid, pullbackCongr_constIso]
  exact constIso_comp_hom e.hom e.inv M

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullbackEquivOfIso shriekIsoOfIso)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem shriekIsoOfIso_const_aug {U V : Scheme.{0}} (e : U ≅ V) (M : Ab.{1}) :
    (shriekIsoOfIso e).hom.app (const U M) ≫ (constIso e.inv M).hom =
      etaleAug e.hom M := by
  let r := restrIsoPullback e.hom
  let q := (pullbackEquivOfIso e).toAdjunction
  let v := (restrConstIso e.hom M).inv
  have hm : (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map (v ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M) := by
    change (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map
        (((constIso e.hom M).inv ≫ r.inv.app (const V M)) ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M)
    rw [Category.assoc, r.inv_hom_id_app, Category.comp_id,
      etaleAug_pullbackEquiv_const_counit,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  exact AugmentationAdjunction.leftAdjointUniq_counit_factor
    (shriekAdj e.hom) q r v (constIso e.inv M).hom hm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)
open WeilConjectures.PoincareDuality.TraceFK (higherShriekConstSourceIso etaleAug shriekIsoOfIso_const_aug)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale.BC7s

private theorem sheaf_abstract {𝒜 ℬ 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒟]
    (I : 𝒜 ⥤ 𝒟) (J' : ℬ ⥤ 𝒟) {a0 a1 a2 : 𝒜} {b0 b1 b2 b3 b4 : ℬ} {d1 d2 : 𝒟}
    {sC : a0 ⟶ a1} {Jψ : a1 ⟶ a2} {s1 : I.obj a1 ⟶ J'.obj b0} {s3 : I.obj a2 ⟶ J'.obj b1}
    {Uψ : b0 ⟶ b1} {cu : b1 ⟶ b2} {s2 : b0 ⟶ b3} {ncu : b3 ⟶ b4} {ψ' : b4 ⟶ b2}
    {sCIej : I.obj a0 ⟶ d1} {m : d1 ⟶ d2} {k : J'.obj b3 ⟶ d1} {k2 : J'.obj b4 ⟶ d2}
    {sCh : d2 ⟶ J'.obj b4}
    (hPaste : sCIej = I.map sC ≫ s1 ≫ J'.map s2 ≫ k) (hN1 : k ≫ m = J'.map ncu ≫ k2)
    (hK : k2 ≫ sCh = 𝟙 _) (hS : I.map Jψ ≫ s3 = s1 ≫ J'.map Uψ)
    (hStar : s2 ≫ ncu ≫ ψ' = Uψ ≫ cu) :
    I.map (sC ≫ Jψ) ≫ s3 ≫ J'.map cu = sCIej ≫ m ≫ sCh ≫ J'.map ψ' := by
  have hStar' : J'.map s2 ≫ J'.map ncu ≫ J'.map ψ' = J'.map Uψ ≫ J'.map cu := by
    rw [← J'.map_comp, ← J'.map_comp, ← J'.map_comp, hStar]
  rw [hPaste, I.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hS, reassoc_of% hN1, reassoc_of% hK, hStar']

private theorem lift_abstract {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (H' : 𝒞 ⥤ 𝒟)
    {x0 x1 : 𝒟} {y0 y1 y2 y3 y4 y5 : 𝒞} {A : x0 ⟶ x1} {B : x1 ⟶ H'.obj y0}
    {C : x0 ⟶ H'.obj y1} {φ : y1 ⟶ y0} {s : y0 ⟶ y2} {c : y2 ⟶ y3} {s2 : y1 ⟶ y4}
    {c2 : y4 ⟶ y5} {φ' : y5 ⟶ y3}
    (hn : A ≫ B = C ≫ H'.map φ) (hSh : φ ≫ s ≫ c = s2 ≫ c2 ≫ φ') :
    A ≫ (B ≫ H'.map s) ≫ H'.map c = (C ≫ H'.map s2) ≫ H'.map c2 ≫ H'.map φ' := by
  have h : H'.map φ ≫ H'.map s ≫ H'.map c = H'.map s2 ≫ H'.map c2 ≫ H'.map φ' := by
    rw [← H'.map_comp, ← H'.map_comp, ← H'.map_comp, ← H'.map_comp, hSh]
  simp only [Category.assoc]
  rw [reassoc_of% hn, h]

set_option backward.isDefEq.respectTransparency.types false in

private theorem sourceIso_hom_app_raw (ℓ : ℕ) [Fact ℓ.Prime] {X Y P S : Scheme.{0}} (e : X ≅ Y)
    (j : Y ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p n).hom.app ν =
      (higherDirectImage p n).map ((shriekCompIso e.hom j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (higherDirectImage p n).map
          ((shriek j).map
            ((shriekIsoOfIso e).hom.app
              ((WeilConjectures.PoincareDuality.TraceFK.Const X).obj ((CurveTr.Lseq ℓ).obj ν)))) ≫
        (higherDirectImage p n).map
          ((shriek j).map ((smallEtalePullbackConstantIso e.inv).hom.app ((CurveTr.Lseq ℓ).obj ν))) := by
  simp only [higherShriekConstSourceIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Functor.comp_map]

private theorem app_Const {D : Type*} [Category* D] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (L : Ab.{1}) :
    α.app ((WeilConjectures.PoincareDuality.TraceFK.Const X).obj L) = α.app (const X L) := rfl

private theorem app_Dsh {D : Type*} [Category* D] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (ν : ℕ) :
    α.app ((CurveTr.Dsh ℓ X).obj ν) = α.app (const X ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem constantIso_app_hom {X Y : Scheme.{0}} (e : X ≅ Y) (L : Ab.{1}) :
    (smallEtalePullbackConstantIso e.inv).hom.app L = (constIso e.inv L).hom := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem sourceIso_hom_app (ℓ : ℕ) [Fact ℓ.Prime] {X Y P S : Scheme.{0}} (e : X ≅ Y)
    (j : Y ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p n).hom.app ν =
      (higherDirectImage p n).map
        ((shriekCompIso e.hom j).hom.app (const X ((CurveTr.Lseq ℓ).obj ν)) ≫
          (shriek j).map (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν))) := by
  rw [sourceIso_hom_app_raw, app_Dsh ℓ (shriekCompIso e.hom j).hom,
    app_Const (shriekIsoOfIso e).hom, constantIso_app_hom, ← shriekIsoOfIso_const_aug,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]

end WeilConjectures.Etale.BC7s

namespace WeilConjectures.Etale

open BC7s

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Transport of the source along an isomorphism commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P S X' Y' P' S' : Scheme.{0}} (e : X ≅ Y) (e' : X' ≅ Y') (j : Y ⟶ P) (j' : Y' ⟶ P')
    [IsOpenImmersion j] [IsOpenImmersion j'] (p : P ⟶ S) (p' : P' ⟶ S')
    {uX : X' ⟶ X} {u : Y' ⟶ Y} {i : P' ⟶ P} {v : S' ⟶ S}
    (hE : IsPullback uX e'.hom e.hom u) (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (n ν : ℕ) :
    (smallEtalePullback v).map ((higherShriekConstSourceIso ℓ e j p n).hom.app ν) ≫
        (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP n).app ν =
      (higherShriekBaseChangeLevels ℓ (e.hom ≫ j) p (e'.hom ≫ j') p' (hE.paste_vert hJ) hP n).app ν ≫
        (higherShriekConstSourceIso ℓ e' j' p' n).hom.app ν := by
  have hPaste := congrArg (fun t => t.app (const X ((CurveTr.Lseq ℓ).obj ν)))
    (shriekCartesianIso_paste_vert hE hJ)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hPaste
  have hN1 : (shriekCompIso e'.hom j').inv.app
        ((smallEtalePullback uX).obj (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
      (shriek (e'.hom ≫ j')).map (constIso uX ((CurveTr.Lseq ℓ).obj ν)).hom =
        (shriek j').map ((shriek e'.hom).map (constIso uX ((CurveTr.Lseq ℓ).obj ν)).hom) ≫
          (shriekCompIso e'.hom j').inv.app (const X' ((CurveTr.Lseq ℓ).obj ν)) :=
    ((shriekCompIso e'.hom j').inv.naturality (constIso uX ((CurveTr.Lseq ℓ).obj ν)).hom).symm
  have hK := (shriekCompIso e'.hom j').inv_hom_id_app (const X' ((CurveTr.Lseq ℓ).obj ν))
  have hS : (smallEtalePullback i).map
        ((shriek j).map (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν))) ≫
      (shriekCartesianIso j i u j' hJ).hom.app (const Y ((CurveTr.Lseq ℓ).obj ν)) =
        (shriekCartesianIso j i u j' hJ).hom.app
            ((shriek e.hom).obj (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
          (shriek j').map ((smallEtalePullback u).map
            (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν))) :=
    (shriekCartesianIso j i u j' hJ).hom.naturality (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν))
  have hStar := (etaleAug_baseChange_cartesian e.hom e'.hom hE ((CurveTr.Lseq ℓ).obj ν)).symm
  have hSh := sheaf_abstract (smallEtalePullback i) (shriek j') hPaste hN1 hK hS hStar
  have hn := (higherDirectImageBaseChangeNat hP n).naturality
    ((shriekCompIso e.hom j).hom.app (const X ((CurveTr.Lseq ℓ).obj ν)) ≫
      (shriek j).map (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν)))
  rw [sourceIso_hom_app, sourceIso_hom_app, higherShriekBaseChangeLevels_app,
    higherShriekBaseChangeLevels_app, higherShriekBaseChange_app, higherShriekBaseChange_app]
  exact lift_abstract (higherDirectImage p' n) hn hSh

end WeilConjectures.Etale
end

end
