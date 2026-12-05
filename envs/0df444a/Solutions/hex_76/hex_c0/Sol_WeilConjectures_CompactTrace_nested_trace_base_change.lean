-- Prove2me | solution 1 for WeilConjectures.CompactTrace.nested_trace_base_change
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T06:39:42.996179+00:00
-- url     : https://prove2.me/submissions/99c8da5f-ef1a-4ba9-b9b6-c971adb6136f

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
import Definitions.hex_05.hex_75.Def_WeilConjectures_CompactTrace_NestedFiberIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CompactTrace.nested_trace_base_change`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

theorem restrUnit_pullback {U X : Scheme.{0}} (i : U ⟶ X) [Etale i] (F : SmallEtaleAbelianSheaf X) :
    (restrAdj i).unit.app F ≫ (smallEtalePushforward i).map ((restrIsoPullback i).hom.app F) =
      (adj i).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F

section Mate
variable {C Y : Scheme.{0}}
  {a : Y ⟶ C}
  [Etale a]
  {β : C ⟶ C}

theorem restrUnit_constIso (A : Ab.{1}) :
    (restrAdj a).unit.app (const C A) = can a A ≫ (smallEtalePushforward a).map (restrConstIso (a := a) A).hom := by
  have e : (restrAdj a).unit.app (const C A) ≫ (smallEtalePushforward a).map (restrConstIso (a := a) A).inv =
      can a A := by
    rw [Iso.symm_inv, Iso.trans_hom, Iso.app_hom, CategoryTheory.Functor.map_comp, ← Category.assoc,
      restrUnit_pullback]
    rfl
  rw [← e, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end Mate

end WeilConjectures.CurveTrace.ConstantBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Pasting
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {U X X' : Scheme.{0}} (j : U ⟶ X) [Etale j] (g : X' ⟶ X)

theorem shriekSiteIso_inv_eq_cartesian (W : SmallEtaleSite U) :
    (shriekSiteIso j g).inv.app W =
      (shriekCartesianSiteIso j g (pullback.fst j g) (pullback.snd j g)
        (IsPullback.of_hasPullback j g)).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [shriekSiteIso, shriekCartesianSiteIso]
  · simp [shriekSiteIso, shriekCartesianSiteIso]

theorem restrPushforwardIso_eq_cartesian :
    restrPushforwardIso j g = restrCartesianPushforwardIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  apply Iso.ext
  ext G : 2
  apply Sheaf.hom_ext
  ext V : 1
  have hN : (shriekSiteIso j g).inv = (shriekCartesianSiteIso j g (pullback.fst j g)
      (pullback.snd j g) (IsPullback.of_hasPullback j g)).hom :=
    NatTrans.ext (funext (shriekSiteIso_inv_eq_cartesian j g))
  simp [restrPushforwardIso, restrCartesianPushforwardIso, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousIso]
  rw [hN]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

namespace WeilConjectures.CompactTrace.RSBCsq

open WeilConjectures.CompactTrace

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem mate_site_gen {U W Y U' V : Scheme.{0}} {j : U ⟶ W} {g : Y ⟶ W}
    {u : U' ⟶ U} {j' : U' ⟶ Y} (h : IsPullback u j' j g) (v : V ⟶ W) :
    ((IsPullback.of_hasPullback (pullback.snd v j) u).paste_vert h).isoPullback.hom ≫
      pullback.lift (pullback.fst _ g ≫ pullback.fst v j) (pullback.snd _ g) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc]
        exact pullback.condition) =
    bcTauLeft h.flip v ≫ pullback.fst (pullback.snd v g) j' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc,
      bcTauLeft_fst_fst]
  · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
      bcTauLeft_fst_snd]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem restrCart_mate_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} [hj : Etale j]
    {g : Y ⟶ W} {u : U' ⟶ U} {j' : U' ⟶ Y} [hj' : Etale j'] (h : IsPullback u j' j g)
    (N : SmallEtaleAbelianSheaf Y) :
    (restrAdj j).unit.app ((smallEtalePushforward g).obj N) ≫
        (smallEtalePushforward j).map
          ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso
            j g u j' h).hom.app N) =
      (smallEtalePushforward g).map ((restrAdj j').unit.app N) ≫
        (bcTheta h.flip).app ((restr j').obj N) := by
  ext V : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_map_app,
    WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_hom_app]
  erw [bcTheta_app]
  change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso,
    NatIso.ofComponents_hom_app, etaleMap_map_left, smallEtaleBaseChange, bcTau, etaleMapAdj]
  simp only [MorphismProperty.Over.isoMk_hom_left]
  dsimp only [MorphismProperty.Over.homMk]
  exact mate_site_gen h (unop V).hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem can_theta_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} {g : Y ⟶ W}
    {u : U' ⟶ U} {j' : U' ⟶ Y} (h : IsPullback u j' j g) (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can g A ≫
        (smallEtalePushforward g).map (WeilConjectures.CurveTrace.ConstantBaseChange.can j' A) ≫
        (bcTheta h.flip).app (const U' A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can j A ≫
        (smallEtalePushforward j).map (WeilConjectures.CurveTrace.ConstantBaseChange.can u A) := by
  have t := bcMap_transpose h.flip (const Y A)
  have nθ := (bcTheta h.flip).naturality (constIso j' A).hom
  have nu := (smallEtalePullbackPushforwardAdjunction j).unit.naturality
    (WeilConjectures.CurveTrace.ConstantBaseChange.can g A)
  have bc := congrArg (fun z => (smallEtalePushforward j).map z)
    (WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const h.flip A)
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map,
    Functor.id_obj, CategoryTheory.Functor.map_comp, Category.assoc] at t nθ nu bc ⊢
  rw [nθ, reassoc_of% t, reassoc_of% nu, bc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem restr_can_cart_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} [hj : Etale j]
    {g : Y ⟶ W} {u : U' ⟶ U} {j' : U' ⟶ Y} [hj' : Etale j'] (h : IsPullback u j' j g)
    (A : Ab.{1}) :
    (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).hom ≫
        (restr j).map (WeilConjectures.CurveTrace.ConstantBaseChange.can g A) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso
          j g u j' h).hom.app (const Y A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can u A ≫ (smallEtalePushforward u).map
        (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j') A).hom := by
  rw [← cancel_epi (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).inv,
    Iso.inv_hom_id_assoc]
  apply ((restrAdj j).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  have u1 := (restrAdj j).unit.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can g A)
  have m := restrCart_mate_gen h (const Y A)
  have hη := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (a := j') A
  have hηj := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (a := j) A
  have hη' : (restrAdj j).unit.app (const W A) ≫ (smallEtalePushforward j).map
      (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).inv =
      WeilConjectures.CurveTrace.ConstantBaseChange.can j A := by
    rw [hηj, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have nθ := (bcTheta h.flip).naturality
    (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j') A).hom
  have gf := can_theta_gen h A
  have hηβ := congrArg (fun z => (smallEtalePushforward g).map z) hη
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map,
    Functor.id_obj, CategoryTheory.Functor.map_comp, Category.assoc] at u1 m hη' nθ gf hηβ ⊢
  rw [← reassoc_of% u1, m, hηβ, Category.assoc, Category.assoc, nθ, reassoc_of% gf,
    reassoc_of% hη']

theorem counit_base_change_abstract {CU CW CY CU' : Type*} [Category* CU]
    [Category* CW] [Category* CY] [Category* CU']
    {jS : CU ⥤ CW} {jR : CW ⥤ CU} (aj : jS ⊣ jR)
    {gP : CW ⥤ CY} {gF : CY ⥤ CW} (ag : gP ⊣ gF)
    {uP : CU ⥤ CU'} {uF : CU' ⥤ CU} (au : uP ⊣ uF)
    {j'S : CU' ⥤ CY} {j'R : CY ⥤ CU'} (aj' : j'S ⊣ j'R)
    (ρ : gF ⋙ jR ≅ j'R ⋙ uF)
    {cU : CU} {cW : CW} {cY : CY} {cU' : CU'}
    (E : cU ⟶ jR.obj cW) (E' : cU' ⟶ j'R.obj cY) (κ : gP.obj cW ⟶ cY) (κ' : uP.obj cU ⟶ cU')
    (hD : E ≫ jR.map (ag.unit.app cW ≫ gF.map κ) ≫ ρ.hom.app cY =
      (au.unit.app cU ≫ uF.map κ') ≫ uF.map E') :
    gP.map (jS.map E ≫ aj.counit.app cW) ≫ κ =
      ((aj.comp ag).leftAdjointUniq ((au.comp aj').ofNatIsoRight ρ.symm)).hom.app cU ≫
        j'S.map κ' ≫ j'S.map E' ≫ aj'.counit.app cY := by
  have hL : ((aj.comp ag).homEquiv cU cY) (gP.map (jS.map E ≫ aj.counit.app cW) ≫ κ) =
      E ≫ jR.map (ag.unit.app cW ≫ gF.map κ) := by
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
    rw [ag.homEquiv_naturality_left, Category.assoc, aj.homEquiv_naturality_left,
      aj.homEquiv_naturality_right, aj.homEquiv_unit, aj.right_triangle_components,
      Category.id_comp, ag.homEquiv_unit]
    rfl
  have hR : ((aj.comp ag).homEquiv cU cY)
      (((aj.comp ag).leftAdjointUniq ((au.comp aj').ofNatIsoRight ρ.symm)).hom.app cU ≫
        j'S.map κ' ≫ j'S.map E' ≫ aj'.counit.app cY) =
      (au.homEquiv _ _) (κ' ≫ E') ≫ ρ.inv.app cY := by
    rw [(aj.comp ag).homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      ← ((au.comp aj').ofNatIsoRight ρ.symm).homEquiv_unit,
      Adjunction.homEquiv_ofNatIsoRight_apply]
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Iso.symm_hom]
    rw [aj'.homEquiv_naturality_left, aj'.homEquiv_naturality_left, aj'.homEquiv_unit,
      aj'.right_triangle_components, Category.comp_id]
  apply ((aj.comp ag).homEquiv cU cY).injective
  rw [hL, hR, ← cancel_mono (ρ.hom.app cY)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hD, au.homEquiv_unit, CategoryTheory.Functor.map_comp, Category.assoc]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem constant_trace_base_change {U W Y : Scheme.{0}}
    (j : U ⟶ W) [hj : Etale j] (g : Y ⟶ W) (Lambda : Ab.{1}) :
    (smallEtalePullback g).map (etaleAug j Lambda) ≫ (constIso g Lambda).hom =
      ((shriekBaseChangeIso j g).app (const U Lambda)).hom ≫
        (shriek (pullback.snd j g)).map (constIso (pullback.fst j g) Lambda).hom ≫
          etaleAug (pullback.snd j g) Lambda := by
  have hD := restr_can_cart_gen (IsPullback.of_hasPullback j g) Lambda
  rw [← WeilConjectures.CurveTrace.Twist.restrPushforwardIso_eq_cartesian] at hD
  exact counit_base_change_abstract (shriekAdj j) (smallEtalePullbackPushforwardAdjunction g)
    (smallEtalePullbackPushforwardAdjunction (pullback.fst j g)) (shriekAdj (pullback.snd j g))
    (restrPushforwardIso j g)
    (((restrIsoPullback j).app (const W Lambda) ≪≫ constIso j Lambda).inv)
    (((restrIsoPullback (pullback.snd j g)).app (const Y Lambda) ≪≫
      constIso (pullback.snd j g) Lambda).inv)
    (constIso g Lambda).hom (constIso (pullback.fst j g) Lambda).hom hD

end WeilConjectures.CompactTrace.RSBCsq

open WeilConjectures.CompactTrace.RSBCsq in
open WeilConjectures WeilConjectures.CompactTrace in

/-- Base change of a nested augmentation -/
theorem _root_.solution {U V W P Y : Scheme.{0}}
    (a : W ⟶ P) [Etale a] (J : V ⟶ W) [Etale J] (j₂ : U ⟶ V) [Etale j₂] (g : Y ⟶ P)
    (Lambda : Ab.{1}) :
    (smallEtalePullback g).map ((shriek a).map ((shriek J).map (etaleAug j₂ Lambda))) ≫
        (WeilConjectures.CompactTrace.sourceFiberIso a J g Lambda).hom =
      (WeilConjectures.CompactTrace.nestedFiberIso a J j₂ g Lambda).hom ≫
        (shriek (pullback.snd a g)).map ((shriek (pullback.snd J (pullback.fst a g))).map
          (etaleAug (pullback.snd j₂ (pullback.fst J (pullback.fst a g))) Lambda)) := by
  have hn := (shriekBaseChangeIso a g).hom.naturality ((shriek J).map (etaleAug j₂ Lambda))
  have hn2 := (shriekBaseChangeIso J (pullback.fst a g)).hom.naturality (etaleAug j₂ Lambda)
  have hjn := constant_trace_base_change j₂ (pullback.fst J (pullback.fst a g)) Lambda
  simp only [Functor.comp_map] at hn hn2
  simp only [WeilConjectures.CompactTrace.sourceFiberIso,
    WeilConjectures.CompactTrace.nestedFiberIso, Iso.trans_hom, Iso.app_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]
  congr 1
  simp only [← CategoryTheory.Functor.map_comp]
  congr 1
  rw [reassoc_of% hn2]
  congr 1
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg _ hjn
end

end
