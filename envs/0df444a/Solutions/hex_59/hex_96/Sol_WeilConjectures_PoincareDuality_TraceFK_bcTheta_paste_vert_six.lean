-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bcTheta_paste_vert_six
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:12.909818+00:00
-- url     : https://prove2.me/submissions/034fc5c8-c349-42c5-b4a9-0ce6c2dc689d

import Mathlib
import Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bcTheta_paste_vert_six`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

lemma pushComp_assoc_app {A B C D : Scheme.{0}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (H : SmallEtaleAbelianSheaf A) :
    (PF c).map ((PC a b).hom.app H) ≫ (PC (a ≫ b) c).hom.app H ≫
        pushEq (Category.assoc a b c) H =
      (PC b c).hom.app ((PF a).obj H) ≫ (PC a (b ≫ c)).hom.app H := by
  have h := congrArg
    (fun e : ((PF a ⋙ PF b) ⋙ PF c) ≅ PF (a ≫ b ≫ c) => e.hom.app H)
    (WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc a b c)
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToIso.hom, eqToHom_app,
    pushEq] using h

lemma pushComp_transport_left {A B C : Scheme.{0}} {a a' : A ⟶ B}
    (e : a = a') (b : B ⟶ C) (H : SmallEtaleAbelianSheaf A) :
    (PF b).map (pushEq e H) ≫ (PC a' b).hom.app H =
      (PC a b).hom.app H ≫ pushEq (congrArg (fun q => q ≫ b) e) H := by
  cases e
  simp only [pushEq, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

lemma pushComp_transport_right {A B C : Scheme.{0}} (a : A ⟶ B)
    {b b' : B ⟶ C} (e : b = b') (H : SmallEtaleAbelianSheaf A) :
    pushEq e ((PF a).obj H) ≫ (PC a b').hom.app H =
      (PC a b).hom.app H ≫ pushEq (congrArg (fun q => a ≫ q) e) H := by
  cases e
  simp only [pushEq, eqToHom_refl, Category.id_comp, Category.comp_id]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Res

namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

variable {P P' Y Y' S S' : Scheme.{0}}
    {i : P' ⟶ P} {p : P ⟶ Y} {p' : P' ⟶ Y'} {v : Y' ⟶ Y}
    {r : Y ⟶ S} {r' : Y' ⟶ S'} {g : S' ⟶ S}
    (hP : IsPullback i p' p v) (hR : IsPullback v r' r g)

/-- Base change of pushforwards pastes vertically -/
theorem _root_.solution (H : SmallEtaleAbelianSheaf P') :
    (PC p r).hom.app ((PF i).obj H) ≫
        (bcTheta (hP.paste_vert hR)).app H =
      (PF r).map ((bcTheta hP).app H) ≫
        (bcTheta hR).app ((PF p').obj H) ≫
        (PF g).map ((PC p' r').hom.app H) := by

  apply (cancel_mono ((PC (p' ≫ r') g).hom.app H)).1
  apply (cancel_mono (pushEq (Category.assoc p' r' g) H)).1
  simp only [Category.assoc]
  have hw :
      pushEq (Category.assoc i p r) H ≫
          pushEq (hP.paste_vert hR).w H ≫
          pushEq (Category.assoc p' r' g) H =
        pushEq (congrArg (fun q => q ≫ r) hP.w) H ≫
          pushEq (Category.assoc p' v r) H ≫
          pushEq (congrArg (fun q => p' ≫ q) hR.w) H := by

    simp only [pushEq, eqToHom_trans] <;> rfl
  have hr :
      (PF r).map ((bcTheta hP).app H) ≫
          (bcTheta hR).app ((PF p').obj H) ≫
          (PF g).map ((PC p' r').hom.app H) ≫
          (PC (p' ≫ r') g).hom.app H ≫
          pushEq (Category.assoc p' r' g) H =
        (PF r).map ((PC i p).hom.app H) ≫
          (PC (i ≫ p) r).hom.app H ≫
          pushEq (congrArg (fun q => q ≫ r) hP.w) H ≫
          pushEq (Category.assoc p' v r) H ≫
          pushEq (congrArg (fun q => p' ≫ q) hR.w) H := by
    rw [pushComp_assoc_app p' r' g H]
    rw [reassoc_of% (theta_pushforwardComp hR ((PF p').obj H))]
    rw [pushComp_transport_right p' hR.w H]
    rw [← reassoc_of% (pushComp_assoc_app p' v r H)]
    rw [← CategoryTheory.Functor.map_comp_assoc,
      theta_pushforwardComp hP H, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% (pushComp_transport_left hP.w r H)]
  calc
    (PC p r).hom.app ((PF i).obj H) ≫
        (bcTheta (hP.paste_vert hR)).app H ≫
        (PC (p' ≫ r') g).hom.app H ≫
        pushEq (Category.assoc p' r' g) H =
      (PF r).map ((PC i p).hom.app H) ≫
        (PC (i ≫ p) r).hom.app H ≫
        pushEq (Category.assoc i p r) H ≫
        pushEq (hP.paste_vert hR).w H ≫
        pushEq (Category.assoc p' r' g) H := by
      rw [reassoc_of% (theta_pushforwardComp (hP.paste_vert hR) H)]
      rw [← reassoc_of% (pushComp_assoc_app i p r H)]
    _ = (PF r).map ((PC i p).hom.app H) ≫
        (PC (i ≫ p) r).hom.app H ≫
        pushEq (congrArg (fun q => q ≫ r) hP.w) H ≫
        pushEq (Category.assoc p' v r) H ≫
        pushEq (congrArg (fun q => p' ≫ q) hR.w) H := by rw [hw]
    _ = (PF r).map ((bcTheta hP).app H) ≫
        (bcTheta hR).app ((PF p').obj H) ≫
        (PF g).map ((PC p' r').hom.app H) ≫
        (PC (p' ≫ r') g).hom.app H ≫
        pushEq (Category.assoc p' r' g) H := hr.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
