-- Prove2me | solution 1 for WeilConjectures.Etale.etale_supportedTrace_eq_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:40.857176+00:00
-- url     : https://prove2.me/submissions/12f5d0de-e3f0-498e-9fbc-d51a50bb89af

import Mathlib
import Definitions.hex_71.hex_04.Def_WeilConjectures_Etale_TraceFlatIntrinsicHeavy
import Definitions.hex_3b.hex_a4.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
import Definitions.hex_1c.hex_c7.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Theorems.hex_88.hex_97.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_transpose
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
import Theorems.hex_61.hex_3f.Thm_WeilConjectures_Etale_TraceFlat_supportedWeightedStalkTrace_eq_sum
import Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app
import Theorems.hex_f2.hex_31.Thm_WeilConjectures_CurveTrace_FrameClass_Monodromy_stalkPullback_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_supportedTrace_eq_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "H" => smallEtalePullback p ⋙ smallEtalePushforward p

variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      supportedWeightedStalkTrace j p s F := by
  let pt := Scheme.pointSmallEtale s
  let τ := (supportedTrace j p).app F
  let α := (supportedToAmbient j p).app F
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hτ := pt.toPresheafFiber_naturality_apply τ.hom V x a
  have hα := pt.toPresheafFiber_naturality_apply α.hom V x a
  exact hτ.trans (((exists_supportedTraceSection j p F V a).choose_spec K s x).trans
    (congrArg (fun z ↦ weightedStalkTrace p s F (fibreWeight p s) z) hα.symm))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.EtalePointExtension

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Stalk

variable {X : Scheme.{0}} {Ω K L : Type} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K]
  [Field L] [IsSepClosed L]

theorem sheafFiberPullbackIso_eqToIso {Y Y' : Scheme.{0}} {x₁ x₂ : Y' ⟶ Y} (h : x₁ = x₂)
    (s : Spec (.of Ω) ⟶ Y') (H : SmallEtaleAbelianSheaf Y) :
    (sheafFiberPullbackIso x₁ s).hom.app H ≫
        (sf (Scheme.pointSmallEtale s)).map ((eqToIso (congrArg smallEtalePullback h)).hom.app H) =
      eqToHom (congrArg (fun x => (sf (Scheme.pointSmallEtale (s ≫ x))).obj H) h) ≫
        (sheafFiberPullbackIso x₂ s).hom.app H := by
  subst h
  simp

end Stalk

section Power

variable {K : Type}
  [Field K]
  [IsAlgClosed K]
  {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K))
  [IsFinite g]
  (f : Aut Z)

variable {Y : Scheme.{0}} (π : Z ⟶ Y) (hσ : f.hom ≫ π = π) (B : SmallEtaleAbelianSheaf Y)

end Power

end WeilConjectures.CurveTrace.EtalePointExtension
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

private theorem graphWeight_eq_one {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)]
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) :
    fibreWeight p (w ≫ (j ≫ p)) (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) = 1 := by

  let σ : Spec (.of K) ⟶ pullback (w ≫ (j ≫ p)) (j ≫ p) :=
    pullback.lift (𝟙 _) w (by rw [Category.id_comp])
  have hσ : σ ≫ pullback.fst (w ≫ (j ≫ p)) (j ≫ p) = 𝟙 _ := pullback.lift_fst _ _ _
  have : Etale (σ ≫ pullback.fst (w ≫ (j ≫ p)) (j ≫ p)) := by rw [hσ]; infer_instance
  have : Etale σ := Etale.of_comp σ (pullback.fst (w ≫ (j ≫ p)) (j ≫ p))
  have : Mono σ := mono_of_mono_fac hσ
  have : IsOpenImmersion σ := IsOpenImmersion.of_flat_of_mono σ
  let ι : pullback (w ≫ (j ≫ p)) (j ≫ p) ⟶ pullback (w ≫ (j ≫ p)) p :=
    pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp) (by simp)
  have hlift : geometricLift p (w ≫ (j ≫ p)) (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) =
      σ ≫ ι := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        pullback.lift_fst, Category.id_comp]
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      have h2 : σ ≫ pullback.snd (w ≫ (j ≫ p)) (j ≫ p) = w := pullback.lift_snd _ _ _
      rw [← Category.assoc σ, h2]
      rfl
  have : IsOpenImmersion (geometricLift p (w ≫ (j ≫ p))
      (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩)) := by rw [hlift]; infer_instance
  have hrange : Set.range (geometricLift p (w ≫ (j ≫ p))
      (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩)) =
      {geometricLift p (w ≫ (j ≫ p)) (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) default} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y default]
    · rintro rfl
      exact ⟨default, rfl⟩
  rw [fibreWeight_eq_singleton_rank p (w ≫ (j ≫ p)) _ _ hrange,
    show geometricLift p (w ≫ (j ≫ p)) (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) ≫
      pullback.fst (w ≫ (j ≫ p)) p = 𝟙 _ from pullback.lift_fst _ _ _]
  exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 (Spec (.of K)))) default

set_option backward.isDefEq.respectTransparency.types false in

private theorem stalk_toPushforward {X Y : Scheme.{0}} (f : X ⟶ Y)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ X)
    {G : SmallEtaleAbelianSheaf Y} {M : SmallEtaleAbelianSheaf X}
    (φ : G ⟶ (smallEtalePushforward f).obj M) :
    (Scheme.pointSmallEtale (t ≫ f)).sheafFiber.map φ ≫ stalkMap f (t ≫ f) M ⟨t, rfl⟩ =
      (sheafFiberPullbackIso f t).hom.app G ≫
        (Scheme.pointSmallEtale t).sheafFiber.map
          (((smallEtalePullbackPushforwardAdjunction f).homEquiv G M).symm φ) := by
  have hφ := (((smallEtalePullbackPushforwardAdjunction f).homEquiv G M).apply_symm_apply φ).symm
  rw [Adjunction.homEquiv_unit] at hφ
  conv_lhs => rw [hφ]
  rw [Functor.map_comp, Category.assoc]
  erw [WeilConjectures.CurveTrace.finiteStalkMap_naturality]
  rw [← Category.assoc, unit_stalkMap]

set_option backward.isDefEq.respectTransparency.types false in

private theorem forgetSupport_app_eq {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    (F : SmallEtaleAbelianSheaf Y) :
    (forgetSupport j p).app F =
      (shriek j).map ((smallEtalePullbackComp j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((smallEtalePullback p).obj F)) ≫
        (shriekAdj j).counit.app ((smallEtalePullback p).obj F) := by
  simp only [forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.rightUnitor_hom_app, Category.id_comp, Functor.map_comp, Iso.symm_hom]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem unit_forgetSupport {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    (F : SmallEtaleAbelianSheaf Y) :
    ((shriekAdj j).unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫
        (restrIsoPullback j).hom.app ((smallEtalePullback (j ≫ p) ⋙ shriek j).obj F)) ≫
      (smallEtalePullback j).map ((forgetSupport j p).app F) =
    (smallEtalePullbackComp j p).hom.app F := by
  rw [forgetSupport_app_eq, Category.assoc, ← (restrIsoPullback j).hom.naturality,
    ← Category.assoc, Functor.map_comp, ← Category.assoc]
  have hu : (shriekAdj j).unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫
      (restr j).map ((shriek j).map ((smallEtalePullbackComp j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((smallEtalePullback p).obj F))) =
      ((smallEtalePullbackComp j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((smallEtalePullback p).obj F)) ≫
        (shriekAdj j).unit.app ((restr j).obj ((smallEtalePullback p).obj F)) :=
    ((shriekAdj j).unit.naturality _).symm
  rw [hu, Category.assoc, Category.assoc]
  erw [(shriekAdj j).right_triangle_components_assoc]
  simp

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem forgetComponent {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] (F : SmallEtaleAbelianSheaf Y)
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekAdj j).unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (restrIsoPullback j).hom.app ((smallEtalePullback (j ≫ p) ⋙ shriek j).obj F)) ≫
      (sheafFiberPullbackIso j w).inv.app ((smallEtalePullback (j ≫ p) ⋙ shriek j).obj F) ≫
      (Scheme.pointSmallEtale (w ≫ j)).sheafFiber.map ((forgetSupport j p).app F) ≫
      (sheafFiberPullbackIso p (w ≫ j)).inv.app F =
    (sheafFiberPullbackIso (j ≫ p) w).inv.app F ≫
      eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj F)
        (Category.assoc w j p).symm) := by
  have hn := (sheafFiberPullbackIso j w).inv.naturality ((forgetSupport j p).app F)
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc ((sheafFiberPullbackIso j w).inv.app _), ← hn]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, unit_forgetSupport]
  have hcs := WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp p j w F
  rw [← cancel_epi (eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj F)
      (Category.assoc w j p)) ≫ (sheafFiberPullbackIso (j ≫ p) w).hom.app F)]
  simp only [Category.assoc]
  rw [reassoc_of% hcs]
  simp

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem graphPullbackComponent {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)]
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) (H : SmallEtaleAbelianSheaf P) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((sectionRestrIso (finiteShriekGraph j p) (finiteShriekGraphRight j p) j
            (finiteShriekGraph_right j p)).hom.app H ≫
          (restrIsoPullback (finiteShriekGraph j p)).hom.app
            ((smallEtalePullback (finiteShriekGraphRight j p)).obj H)) ≫
      (sheafFiberPullbackIso (finiteShriekGraph j p) w).inv.app
        ((smallEtalePullback (finiteShriekGraphRight j p)).obj H) ≫
      (sheafFiberPullbackIso (finiteShriekGraphRight j p) (w ≫ finiteShriekGraph j p)).inv.app H =
    (sheafFiberPullbackIso j w).inv.app H ≫
      eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj H)
        ((congrArg (fun x => w ≫ x) (finiteShriekGraph_right j p)).symm.trans
          (Category.assoc w (finiteShriekGraph j p) (finiteShriekGraphRight j p)).symm)) := by
  have hm : (sectionRestrIso (finiteShriekGraph j p) (finiteShriekGraphRight j p) j
        (finiteShriekGraph_right j p)).hom.app H ≫
      (restrIsoPullback (finiteShriekGraph j p)).hom.app
        ((smallEtalePullback (finiteShriekGraphRight j p)).obj H) =
      (eqToIso (congrArg smallEtalePullback (finiteShriekGraph_right j p).symm)).hom.app H ≫
        (smallEtalePullbackComp (finiteShriekGraph j p) (finiteShriekGraphRight j p)).hom.app H := by
    simp [sectionRestrIso]
  have hcs := WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp
    (finiteShriekGraphRight j p) (finiteShriekGraph j p) w H
  have hcs' := (eqToHom_comp_iff _ _ _).1 hcs
  have he := WeilConjectures.CurveTrace.EtalePointExtension.sheafFiberPullbackIso_eqToIso
    (finiteShriekGraph_right j p).symm w H
  rw [hm, ← cancel_epi ((sheafFiberPullbackIso j w).hom.app H), Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% he, reassoc_of% hcs']
  simp

private theorem eqToHom_stalk_map {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    {s₁ s₂ : Spec (.of K) ⟶ X} (hs : s₁ = s₂) {T T' : SmallEtaleAbelianSheaf X} (g : T ⟶ T') :
    eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj T) hs) ≫
        (Scheme.pointSmallEtale s₂).sheafFiber.map g =
      (Scheme.pointSmallEtale s₁).sheafFiber.map g ≫
        eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj T') hs) := by
  subst hs
  simp

private theorem eqToHom_componentIso {P Y : Scheme.{0}} (p : P ⟶ Y)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
    (t : FibPt p s) (q : Spec (.of K) ⟶ P) (hq : q = t.val) :
    eqToHom (congrArg (fun x => (Scheme.pointSmallEtale x).sheafFiber.obj
        ((smallEtalePullback p).obj F)) hq) ≫ (componentIso p s F t).hom =
      (sheafFiberPullbackIso p q).inv.app F ≫
        eqToHom (congrArg (fun x => (Scheme.pointSmallEtale x).sheafFiber.obj F)
          ((congrArg (· ≫ p) hq).trans t.property)) := by
  subst hq
  obtain ⟨tv, ht⟩ := t
  subst ht
  simp [componentIso]

private theorem graphChain {C : Type*} [Category C]
    {G0 S1 S2 T Zt Fs Bw Pw Tb Dw Hj Zj Fs' : C}
    (η : G0 ⟶ S1) (ai : S1 ⟶ S2) (sm : S2 ⟶ T) (fg : T ⟶ Zt) (ci : Zt ⟶ Fs)
    (y : G0 ⟶ Bw) (x : Bw ⟶ Pw) (sm' : Pw ⟶ Tb) (ri : Tb ⟶ T)
    (key : η ≫ ai ≫ sm = y ≫ x ≫ sm' ≫ ri)
    (m : Bw ⟶ Dw) (di : Dw ⟶ Tb) (V1 : x ≫ sm' = m ≫ di)
    (ji : Bw ⟶ Hj) (e1 : Hj ⟶ T) (V2 : m ≫ di ≫ ri = ji ≫ e1)
    (fj : Hj ⟶ Zj) (e2 : Zj ⟶ Zt) (E : e1 ≫ fg = fj ≫ e2)
    (pi : Zj ⟶ Fs') (e3 : Fs' ⟶ Fs) (CI : e2 ≫ ci = pi ≫ e3)
    (ai' : G0 ⟶ Fs) (e4 : Fs ⟶ Fs') (V3 : y ≫ ji ≫ fj ≫ pi = ai' ≫ e4) (he : e4 ≫ e3 = 𝟙 _) :
    η ≫ ai ≫ sm ≫ fg ≫ ci = ai' := by
  rw [reassoc_of% key, reassoc_of% V1, reassoc_of% V2, reassoc_of% E, CI, reassoc_of% V3, he,
    Category.comp_id]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem entryFormula {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] (F : SmallEtaleAbelianSheaf Y)
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U)
    (t' : FibPt (finiteShriekGraphLeft j p) w) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)) ≫
      (sheafFiberPullbackIso (j ≫ p) w).inv.app
        ((smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      stalkMap p (w ≫ (j ≫ p)) ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
        (fibPtEquiv (finiteShriekSquare j p) w t') =
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekAdj j).unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (restrIsoPullback j).hom.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      (Scheme.pointSmallEtale w).sheafFiber.map
        ((sectionSupportedUnit (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
          (finiteShriekGraphRight j p) j (finiteShriekGraph_left j p)
          (finiteShriekGraph_right j p)).app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      stalkMap (finiteShriekGraphLeft j p) w ((smallEtalePullback (finiteShriekGraphRight j p)).obj
          ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) t' ≫
      (sheafFiberPullbackIso (finiteShriekGraphRight j p) t'.val).inv.app
        ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) := by
  have hbc := finiteBaseChange_stalkMap (finiteShriekSquare j p) w
    ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) t'
  have hunit := compFiniteUnit_after_bc j p ((smallEtalePullback (j ≫ p)).obj F)
  have key' : ((Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)) ≫
      (sheafFiberPullbackIso (j ≫ p) w).inv.app
        ((smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      stalkMap p (w ≫ (j ≫ p)) ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
        (fibPtEquiv (finiteShriekSquare j p) w t')) ≫
      (sheafFiberPullbackIso (finiteShriekGraphRight j p) t'.val).hom.app
        ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) =
      (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekAdj j).unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (restrIsoPullback j).hom.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      (Scheme.pointSmallEtale w).sheafFiber.map
        ((sectionSupportedUnit (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
          (finiteShriekGraphRight j p) j (finiteShriekGraph_left j p)
          (finiteShriekGraph_right j p)).app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      stalkMap (finiteShriekGraphLeft j p) w ((smallEtalePullback (finiteShriekGraphRight j p)).obj
          ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) t' := by
    rw [Category.assoc, Category.assoc, ← hbc, Iso.inv_hom_id_app_assoc,
      ← Functor.map_comp_assoc]
    erw [hunit]
    rw [Functor.map_comp, Category.assoc]
  refine (((sheafFiberPullbackIso (finiteShriekGraphRight j p) t'.val).app
    ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))).eq_comp_inv.mpr key').trans ?_
  simp only [Category.assoc, Iso.app_inv]

set_option backward.isDefEq.respectTransparency.types false in

private theorem stalkMap_id_eq {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    (w : Spec (.of K) ⟶ V) (h : w ≫ 𝟙 V = w) (M : SmallEtaleAbelianSheaf V) :
    stalkMap (𝟙 V) w M ⟨w, h⟩ =
      (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardId V).hom.app M) := by
  apply (Scheme.pointSmallEtale w).presheafFiber_hom_ext
  intro W x
  erw [toPresheafFiber_stalkMap]
  change _ = (Scheme.pointSmallEtale w).toPresheafFiber W x _ ≫
    (Scheme.pointSmallEtale w).presheafFiber.map ((smallEtalePushforwardId V).hom.app M).hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality, smallEtalePushforwardId_hom_app_app]
  erw [GrothendieckTopology.Point.toPresheafFiber_w]
  congr 1
  apply Over.OverMorphism.ext
  change pullback.lift x.left w _ =
    x.left ≫ pullback.lift (𝟙 W.left) W.hom (by simp)
  apply pullback.hom_ext
  · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
  · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
    exact (Over.w x).symm

private theorem stalkMap_eqId {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    (w : Spec (.of K) ⟶ V) (e : V ⟶ V) (he : e = 𝟙 V) (h : w ≫ e = w)
    (M : SmallEtaleAbelianSheaf V) :
    (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardId V).inv.app M ≫
        (eqToIso (congrArg (fun g ↦ smallEtalePushforward g) he)).inv.app M) ≫
      stalkMap e w M ⟨w, h⟩ = 𝟙 _ := by
  subst he
  rw [stalkMap_id_eq w h M]
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem restr_graphMap {V P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d]
    [IsClosedImmersion d] {M : SmallEtaleAbelianSheaf V} {N : SmallEtaleAbelianSheaf P}
    (m : M ⟶ (restr d).obj N) :
    (restr d).map ((smallEtalePushforward d).map m ≫ (ShriekFin.clopenIso d).inv.app ((restr d).obj N) ≫
        (shriekAdj d).counit.app N) = (ShriekFin.rho d).hom.app M ≫ m := by
  have h3 : (restr d).map ((ShriekFin.clopenIso d).inv.app ((restr d).obj N)) =
      (ShriekFin.rho d).hom.app ((restr d).obj N) ≫ (shriekAdj d).unit.app ((restr d).obj N) := by
    rw [← cancel_mono ((restr d).map ((ShriekFin.clopenIso d).hom.app ((restr d).obj N))),
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.assoc]
    change 𝟙 _ = _ ≫ (shriekAdj d).unit.app _ ≫ (restr d).map ((ShriekFin.alpha d).app _)
    rw [ShriekFin.unit_restr_alpha, Iso.hom_inv_id_app]
    rfl
  rw [Functor.map_comp, Functor.map_comp, h3, Category.assoc]
  erw [(shriekAdj d).right_triangle_components]
  erw [Category.comp_id]
  exact (ShriekFin.rho d).hom.naturality m

set_option backward.isDefEq.respectTransparency.types false in

private theorem restrIso_rho {V P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d]
    [IsClosedImmersion d] (M : SmallEtaleAbelianSheaf V) :
    (restrIsoPullback d).inv.app ((smallEtalePushforward d).obj M) ≫ (ShriekFin.rho d).hom.app M =
      (smallEtalePullbackPushforwardAdjunction d).counit.app M := by
  rw [restrIsoPullback, Adjunction.leftAdjointUniq_inv_app]
  exact Adjunction.leftAdjointUniq_hom_app_counit _ _ M

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem stalk_graphMap {V P' : Scheme.{0}} (d : V ⟶ P') [IsOpenImmersion d]
    [IsClosedImmersion d] {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ V)
    {M : SmallEtaleAbelianSheaf V} {N : SmallEtaleAbelianSheaf P'} (m : M ⟶ (restr d).obj N)
    (k : (smallEtalePushforward d).obj M ⟶ N)
    (hk : (restr d).map k = (ShriekFin.rho d).hom.app M ≫ m) :
    (Scheme.pointSmallEtale (w ≫ d)).sheafFiber.map k =
      stalkMap d (w ≫ d) M ⟨w, rfl⟩ ≫
        (Scheme.pointSmallEtale w).sheafFiber.map (m ≫ (restrIsoPullback d).hom.app N) ≫
        (sheafFiberPullbackIso d w).inv.app N := by
  have hL := stalk_toPushforward d w (𝟙 ((smallEtalePushforward d).obj M))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_id, Category.id_comp] at hL
  have hPB : (smallEtalePullback d).map k =
      (smallEtalePullbackPushforwardAdjunction d).counit.app M ≫ m ≫
        (restrIsoPullback d).hom.app N := by
    have hn := (restrIsoPullback d).hom.naturality k
    rw [← restrIso_rho, Category.assoc, ← Category.assoc ((ShriekFin.rho d).hom.app M), ← hk, hn,
      Iso.inv_hom_id_app_assoc]
  have hn1 := (sheafFiberPullbackIso d w).hom.naturality k
  rw [Functor.comp_map, hPB] at hn1
  rw [hL, ← cancel_mono ((sheafFiberPullbackIso d w).hom.app N), hn1]
  simp

private theorem pushChain {C : Type*} [Category C] {A0 A1 A2 T : C}
    (P : A0 ⟶ A1) (a : A0 ⟶ A2) (ci : A2 ⟶ A1) (hP : P = a ≫ ci) (ch : A1 ⟶ A2)
    (hcc : ci ≫ ch = 𝟙 _) (s1 : A1 ⟶ T) (s2 : T ⟶ A0) (s3 : A2 ⟶ A0)
    (hc : ch ≫ s3 = s1 ≫ s2) (hid : a ≫ s3 = 𝟙 _) : P ≫ s1 ≫ s2 = 𝟙 _ := by
  rw [hP, Category.assoc, ← hc, reassoc_of% hcc, hid]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem stalk_sectionPush {V P' : Scheme.{0}} (d : V ⟶ P') [IsOpenImmersion d]
    [IsClosedImmersion d] (q : P' ⟶ V) (hd : d ≫ q = 𝟙 V) {K : Type} [Field K] [IsAlgClosed K]
    (w : Spec (.of K) ⟶ V) (M : SmallEtaleAbelianSheaf V) :
    (Scheme.pointSmallEtale w).sheafFiber.map ((sectionPushIso d q hd).inv.app M) ≫
      stalkMap q w ((smallEtalePushforward d).obj M) (sectionGraphPoint w d q hd) ≫
      stalkMap d (w ≫ d) M ⟨w, rfl⟩ = 𝟙 _ := by
  have hw : w ≫ (d ≫ q) = w := by rw [hd, Category.comp_id]
  have hc := stalkMap_comp d q w ⟨w, hw⟩ M
  have hid := stalkMap_eqId w (d ≫ q) hd hw M
  have hP : (Scheme.pointSmallEtale w).sheafFiber.map ((sectionPushIso d q hd).inv.app M) =
      (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardId V).inv.app M ≫
        (eqToIso (congrArg (fun g ↦ smallEtalePushforward g) hd)).inv.app M) ≫
      (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardComp d q).inv.app M) := by
    rw [← Functor.map_comp]
    simp [sectionPushIso]
  have hcc : (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardComp d q).inv.app M) ≫
      (Scheme.pointSmallEtale w).sheafFiber.map ((smallEtalePushforwardComp d q).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact pushChain _ _ _ hP _ hcc _ _ _ hc hid

private theorem sectionChain {C : Type*} [Category C] {A B T A' T' D : C}
    (x : A ⟶ B) (smN : B ⟶ T) (pinv : A ⟶ A') (pk : A' ⟶ B) (F1 : x = pinv ≫ pk)
    (smM : A' ⟶ T') (sk : T' ⟶ T) (F2 : pk ≫ smN = smM ≫ sk)
    (smd : T' ⟶ A) (q : A ⟶ D) (si : D ⟶ T) (F3 : sk = smd ≫ q ≫ si)
    (F4 : pinv ≫ smM ≫ smd = 𝟙 _) : x ≫ smN = q ≫ si := by
  rw [F1, Category.assoc, F2, F3, reassoc_of% F4]

private theorem graphSectionComponent {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)]
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) (H : SmallEtaleAbelianSheaf P) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((sectionSupportedUnit (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
          (finiteShriekGraphRight j p) j (finiteShriekGraph_left j p)
          (finiteShriekGraph_right j p)).app H) ≫
      stalkMap (finiteShriekGraphLeft j p) w ((smallEtalePullback (finiteShriekGraphRight j p)).obj H)
        (sectionGraphPoint w (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
          (finiteShriekGraph_left j p)) =
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((sectionRestrIso (finiteShriekGraph j p) (finiteShriekGraphRight j p) j
            (finiteShriekGraph_right j p)).hom.app H ≫
          (restrIsoPullback (finiteShriekGraph j p)).hom.app
            ((smallEtalePullback (finiteShriekGraphRight j p)).obj H)) ≫
      (sheafFiberPullbackIso (finiteShriekGraph j p) w).inv.app
        ((smallEtalePullback (finiteShriekGraphRight j p)).obj H) := by
  have F1 := sectionSupportedUnit_app (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
    (finiteShriekGraphRight j p) j (finiteShriekGraph_left j p) (finiteShriekGraph_right j p) H
  have F2 := WeilConjectures.CurveTrace.finiteStalkMap_naturality (finiteShriekGraphLeft j p) w
    ((smallEtalePushforward (finiteShriekGraph j p)).map
        ((sectionRestrIso (finiteShriekGraph j p) (finiteShriekGraphRight j p) j
          (finiteShriekGraph_right j p)).hom.app H) ≫
      (ShriekFin.clopenIso (finiteShriekGraph j p)).inv.app
        ((restr (finiteShriekGraph j p)).obj ((smallEtalePullback (finiteShriekGraphRight j p)).obj H)) ≫
      (shriekAdj (finiteShriekGraph j p)).counit.app
        ((smallEtalePullback (finiteShriekGraphRight j p)).obj H))
    (sectionGraphPoint w (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
      (finiteShriekGraph_left j p))
  have F3 := stalk_graphMap (finiteShriekGraph j p) w
    ((sectionRestrIso (finiteShriekGraph j p) (finiteShriekGraphRight j p) j
      (finiteShriekGraph_right j p)).hom.app H) _
    (restr_graphMap (finiteShriekGraph j p) ((sectionRestrIso (finiteShriekGraph j p)
      (finiteShriekGraphRight j p) j (finiteShriekGraph_right j p)).hom.app H))
  have F4 := stalk_sectionPush (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
    (finiteShriekGraph_left j p) w ((smallEtalePullback j).obj H)
  exact sectionChain _ _ _ _ (congrArg (Scheme.pointSmallEtale w).sheafFiber.map F1 |>.trans
    (Functor.map_comp _ _ _)) _ _ F2 _ _ _ F3 F4

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem graphComponent {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] (F : SmallEtaleAbelianSheaf Y)
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)) ≫
      (sheafFiberPullbackIso (j ≫ p) w).inv.app
        ((smallEtalePushforward p).obj ((smallEtalePullback (j ≫ p) ⋙ shriek j).obj F)) ≫
      supportedStalkComponent j p (w ≫ (j ≫ p)) F
        (shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) =
    (sheafFiberPullbackIso (j ≫ p) w).inv.app F := by
  have h0 : w ≫ j = (w ≫ finiteShriekGraph j p) ≫ finiteShriekGraphRight j p :=
    (congrArg (fun x => w ≫ x) (finiteShriekGraph_right j p)).symm.trans
      (Category.assoc w (finiteShriekGraph j p) (finiteShriekGraphRight j p)).symm
  have hk := entryFormula j p F w (sectionGraphPoint w (finiteShriekGraph j p)
    (finiteShriekGraphLeft j p) (finiteShriekGraph_left j p))
  have h1 := graphSectionComponent j p w ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
  have h2 := graphPullbackComponent j p w ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
  have h3 := eqToHom_stalk_map h0 ((forgetSupport j p).app F)
  have h4 := eqToHom_componentIso p (w ≫ (j ≫ p)) F (fibPtEquiv (finiteShriekSquare j p) w
    (sectionGraphPoint w (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
      (finiteShriekGraph_left j p))) (w ≫ j) h0
  have h5 := forgetComponent j p F w
  rw [← fibPtEquiv_sectionGraphPoint j p w, supportedStalkComponent]
  exact graphChain _ _ _ _ _ _ _ _ _ hk _ _ h1 _ _ h2 _ _ h3 _ _ h4 _ _ h5 (by simp)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem offGraphComponent {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] (F : SmallEtaleAbelianSheaf Y)
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) (t : FibPt p (w ≫ (j ≫ p)))
    (ht : t ≠ shriekCompLift j p (w ≫ (j ≫ p)) ⟨w, rfl⟩) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)) ≫
      (sheafFiberPullbackIso (j ≫ p) w).inv.app
        ((smallEtalePushforward p).obj ((smallEtalePullback (j ≫ p) ⋙ shriek j).obj F)) ≫
      supportedStalkComponent j p (w ≫ (j ≫ p)) F t = 0 := by
  obtain ⟨t', rfl⟩ := (fibPtEquiv (finiteShriekSquare j p) w).surjective t
  have hne : t' ≠ sectionGraphPoint w (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
      (finiteShriekGraph_left j p) := by
    rintro rfl
    exact ht (fibPtEquiv_sectionGraphPoint j p w)
  have hv : t'.val default ∉ Set.range (finiteShriekGraph j p) := fun hm ↦
    hne (sectionGraphPoint_of_range _ _ (finiteShriekGraph_left j p) w t' hm)
  have hbc := finiteBaseChange_stalkMap (finiteShriekSquare j p) w
    ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) t'
  have hunit := compFiniteUnit_after_bc j p ((smallEtalePullback (j ≫ p)).obj F)
  have hzero := sectionSupportedUnit_stalk_off (finiteShriekGraph j p) (finiteShriekGraphLeft j p)
    (finiteShriekGraphRight j p) j (finiteShriekGraph_left j p)
    (finiteShriekGraph_right j p) w t' hv ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
  have key' : ((Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)) ≫
      (sheafFiberPullbackIso (j ≫ p) w).inv.app
        ((smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))) ≫
      stalkMap p (w ≫ (j ≫ p)) ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))
        (fibPtEquiv (finiteShriekSquare j p) w t')) ≫
      (sheafFiberPullbackIso (finiteShriekGraphRight j p) t'.val).hom.app
        ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) = 0 := by
    rw [Category.assoc, Category.assoc, ← hbc, Iso.inv_hom_id_app_assoc,
      ← Functor.map_comp_assoc]
    erw [hunit]
    rw [Functor.map_comp, Category.assoc, hzero, comp_zero]
  have key := (cancel_mono ((sheafFiberPullbackIso (finiteShriekGraphRight j p) t'.val).hom.app
    ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)))).mp (key'.trans zero_comp.symm)
  have h2 := key =≫ ((Scheme.pointSmallEtale (fibPtEquiv (finiteShriekSquare j p) w t').val).sheafFiber.map
      ((forgetSupport j p).app F) ≫
    (componentIso p (w ≫ (j ≫ p)) F (fibPtEquiv (finiteShriekSquare j p) w t')).hom)
  have h3 := h2.trans zero_comp
  simp only [Category.assoc] at h3
  exact h3

set_option backward.isDefEq.respectTransparency.types false in

private theorem etaleUnitTrace_stalk {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] (F : SmallEtaleAbelianSheaf Y)
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (.of K) ⟶ U) :
    (Scheme.pointSmallEtale w).sheafFiber.map
        ((shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (smallEtalePullback (j ≫ p)).map ((supportedTrace j p).app F)) = 𝟙 _ := by
  classical
  let α := sheafFiberPullbackIso (j ≫ p) w
  let s := w ≫ (j ≫ p)
  let t₀ := shriekCompLift j p s ⟨w, rfl⟩
  let H := (smallEtalePullback (j ≫ p) ⋙ shriek j).obj F
  let η := (shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F)
  let ψ := (Scheme.pointSmallEtale w).sheafFiber (A := Ab.{1})
  letI : Finite (FibPt p s) := fibPt_finite
  letI : Fintype (FibPt p s) := Fintype.ofFinite _
  have hnat : ψ.map ((smallEtalePullback (j ≫ p)).map ((supportedTrace j p).app F)) =
      α.inv.app ((smallEtalePushforward p).obj H) ≫
        (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) ≫ α.hom.app F := by
    rw [← Category.assoc, ← α.inv.naturality, Category.assoc]
    erw [Iso.inv_hom_id_app]
    rw [Category.comp_id]
    rfl
  have hsum : ψ.map η ≫ α.inv.app ((smallEtalePushforward p).obj H) ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) = α.inv.app F := by
    rw [supportedTrace_stalk, supportedWeightedStalkTrace_eq_sum, finsum_eq_sum_of_fintype,
      Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single t₀]
    · rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, graphWeight_eq_one j p w, one_smul]
      exact graphComponent j p F w
    · intro t _ ht
      rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, offGraphComponent j p F w t ht,
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ t₀) h
  rw [Functor.map_comp, hnat, ← Category.assoc, ← Category.assoc, Category.assoc (ψ.map η), hsum,
    Iso.inv_hom_id_app]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem etaleUnitTrace {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F) ≫
        (smallEtalePullback (j ≫ p)).map ((supportedTrace j p).app F) = 𝟙 _ := by
  have hP' := isConservative_pointSmallEtale_ulift (fun x : U ↦ algPt U x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  apply (hP'.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨x⟩⟩
  change (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt U x))).sheafFiber.map _ =
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt U x))).sheafFiber.map _
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _), NatTrans.naturality,
    NatTrans.naturality, etaleUnitTrace_stalk j p F (algPt U x), CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The trace with supports of an étale map factored through a finite map is the adjunction counit (no flatness assumed) -/
theorem _root_.solution
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] :
    ∀ F : SmallEtaleAbelianSheaf Y,
        (shriek (j ≫ p)).map ((restrIsoPullback (j ≫ p)).inv.app F) ≫
          (shriekAdj (j ≫ p)).counit.app F =
        (shriekCompFiniteIso j p).hom.app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (supportedTrace j p).app F := by
  intro F
  let A := (shriekAdj (j ≫ p)).ofNatIsoRight (restrIsoPullback (j ≫ p))
  apply (A.homEquiv ((smallEtalePullback (j ≫ p)).obj F) F).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hc : (shriek (j ≫ p)).map ((restrIsoPullback (j ≫ p)).inv.app F) ≫
      (shriekAdj (j ≫ p)).counit.app F = A.counit.app F := rfl
  have ht : A.unit.app ((smallEtalePullback (j ≫ p)).obj F) ≫ (smallEtalePullback (j ≫ p)).map
      ((shriekCompFiniteIso j p).hom.app ((smallEtalePullback (j ≫ p)).obj F)) =
        (shriekCompFiniteUnit j p).app ((smallEtalePullback (j ≫ p)).obj F) :=
    shriekCompFiniteMap_transpose j p _
  rw [hc, A.right_triangle_components F, CategoryTheory.Functor.map_comp, ← Category.assoc, ht]
  exact (etaleUnitTrace j p F).symm
end

end
