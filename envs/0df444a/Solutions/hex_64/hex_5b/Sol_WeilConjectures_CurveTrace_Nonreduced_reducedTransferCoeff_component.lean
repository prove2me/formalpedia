-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_component
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:49:59.230989+00:00
-- url     : https://prove2.me/submissions/13556a7e-c1a0-42a9-a28c-07e3bd018d82

import Mathlib
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_33.hex_c1.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
import Theorems.hex_15.hex_8f.Thm_WeilConjectures_Etale_TraceFlat_componentIso_comp
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_component`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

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

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem pushforward_assoc_for_mates :
    Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
      smallEtalePushforwardComp f (g ≫ l) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePushforwardComp f g) (smallEtalePushforward l) ≪≫
      smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)) := by
  have h := smallEtalePushforwardComp_assoc f g l
  calc
    _ = (Functor.associator _ _ _).symm ≪≫
        ((Functor.associator _ _ _) ≪≫
          Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
          smallEtalePushforwardComp f (g ≫ l)) := by simp
    _ = _ := by rw [← h]

theorem smallEtalePullbackMate_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l)
      (Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 (f ≫ g))
        (smallEtalePushforwardComp f g)) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 (f ≫ g)) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp (f ≫ g) l ≪≫
          eqToIso (congrArg smallEtalePushforward (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 g) (𝒜 (g ≫ l))
          (smallEtalePushforwardComp g l)) (smallEtalePullback f) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 (g ≫ l)) (𝒜 f) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp f (g ≫ l)) :=
  Adjunction.leftAdjointCompIso_assoc (𝒜 l) (𝒜 g) (𝒜 f) (𝒜 (g ≫ l)) (𝒜 (f ≫ g))
    (𝒜 (f ≫ g ≫ l)) (smallEtalePushforwardComp g l) (smallEtalePushforwardComp f g)
    (smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)))
    (smallEtalePushforwardComp f (g ≫ l)) (pushforward_assoc_for_mates f g l)
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

theorem mateComp_transport {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (e : f ≫ g = h) :
    Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 h)
      (smallEtalePushforwardComp f g ≪≫ eqToIso (congrArg smallEtalePushforward e)) =
    (smallEtalePullbackComp f g).symm ≪≫ eqToIso (congrArg smallEtalePullback e) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl, smallEtalePullbackComp]
  rfl
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem smallEtalePullbackComp_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm := by
  have h := smallEtalePullbackMate_assoc f g l
  rw [mateComp_transport (f ≫ g) l (f ≫ g ≫ l) (Category.assoc f g l)] at h
  change Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm at h
  exact h
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (sqPullIso sqPullIso_hom_app pullbackCongr)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback
local notation "C" => smallEtalePullbackComp
local notation "FS" => WeilConjectures.Etale.TraceFlat.forgetSupport

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4f_forgetSupport_app {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) (F : SmallEtaleAbelianSheaf Y) :
    (FS j p).app F =
      (shriek j).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
      (shriekAdj j).counit.app ((PB p).obj F) := by
  simp only [WeilConjectures.Etale.TraceFlat.forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4f_assoc {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)
    (H : SmallEtaleAbelianSheaf Z) :
    eqToHom (congrArg (fun m ↦ (PB m).obj H) (Category.assoc f g l).symm) ≫
        (C (f ≫ g) l).hom.app H ≫ (C f g).hom.app ((PB l).obj H) =
      (C f (g ≫ l)).hom.app H ≫ (PB f).map ((C g l).hom.app H) := by
  have h := congrArg (fun φ ↦ NatTrans.app φ H) (congrArg Iso.inv
    (WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePullbackComp_assoc f g l))
  simpa using h

private theorem q4f_congr {X Y Z : Scheme.{0}} {a b : X ⟶ Y} (h : a = b) (l : Y ⟶ Z)
    (H : SmallEtaleAbelianSheaf Z) :
    (C a l).hom.app H ≫ (pullbackCongr h).hom.app ((PB l).obj H) ≫ (C b l).inv.app H =
      eqToHom (congrArg (fun m ↦ (PB (m ≫ l)).obj H) h) := by
  subst h
  simp [pullbackCongr]

private theorem q4f_paste_abs {CQ CP CU CP' CU' : Type*} [Category CQ] [Category CP] [Category CU] [Category CP']
    [Category CU'] {Fp : CQ ⥤ CP} {Fj : CP ⥤ CU} {Fu : CU ⥤ CU'} {Fi : CP ⥤ CP'} {Fj' : CP' ⥤ CU'}
    {Fjp : CQ ⥤ CU} {Fip : CQ ⥤ CP'} {Fuj Fj'i : CP ⥤ CU'} {Fu_jp Fuj_p Fj'i_p Fj'_ip : CQ ⥤ CU'}
    {Cjp : Fjp ≅ Fp ⋙ Fj} {Cip : Fip ≅ Fp ⋙ Fi} {Cuj : Fuj ≅ Fj ⋙ Fu} {Cj'i : Fj'i ≅ Fi ⋙ Fj'}
    {Cu_jp : Fu_jp ≅ Fjp ⋙ Fu} {Cuj_p : Fuj_p ≅ Fp ⋙ Fuj} {Cj'i_p : Fj'i_p ≅ Fp ⋙ Fj'i}
    {Cj'_ip : Fj'_ip ≅ Fip ⋙ Fj'} {pc : Fuj ≅ Fj'i} {S : Fj ⋙ Fu ≅ Fi ⋙ Fj'} {F : CQ}
    {e1 : Fu_jp.obj F = Fuj_p.obj F} {e2' : Fj'_ip.obj F = Fj'i_p.obj F} {e3 : Fuj_p.obj F = Fj'i_p.obj F}
    {e : Fu_jp.obj F = Fj'_ip.obj F} {mc : Fu.obj (Fjp.obj F) ⟶ Fj'_ip.obj F}
    (hS : S.hom.app (Fp.obj F) = Cuj.inv.app (Fp.obj F) ≫ pc.hom.app (Fp.obj F) ≫ Cj'i.hom.app (Fp.obj F))
    (hA1 : eqToHom e1 ≫ Cuj_p.hom.app F ≫ Cuj.hom.app (Fp.obj F) = Cu_jp.hom.app F ≫ Fu.map (Cjp.hom.app F))
    (hA2 : eqToHom e2' ≫ Cj'i_p.hom.app F ≫ Cj'i.hom.app (Fp.obj F) =
      Cj'_ip.hom.app F ≫ Fj'.map (Cip.hom.app F))
    (hC : Cuj_p.hom.app F ≫ pc.hom.app (Fp.obj F) ≫ Cj'i_p.inv.app F = eqToHom e3)
    (hmc : mc = Cu_jp.inv.app F ≫ eqToHom e) :
    Fu.map (Cjp.hom.app F) ≫ S.hom.app (Fp.obj F) ≫ Fj'.map (Cip.inv.app F) = mc ≫ Cj'_ip.hom.app F := by
  rw [hmc]
  have P1 : Fu.map (Cjp.hom.app F) ≫ Cuj.inv.app (Fp.obj F) = Cu_jp.inv.app F ≫ eqToHom e1 ≫ Cuj_p.hom.app F := by
    rw [← cancel_epi (Cu_jp.hom.app F), Iso.hom_inv_id_app_assoc, ← reassoc_of% hA1]
    simp
  have P3 : Cj'i.hom.app (Fp.obj F) ≫ Fj'.map (Cip.inv.app F) =
      Cj'i_p.inv.app F ≫ eqToHom e2'.symm ≫ Cj'_ip.hom.app F := by
    rw [← cancel_mono (Fj'.map (Cip.hom.app F))]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rw [← hA2]
    simp
  calc Fu.map (Cjp.hom.app F) ≫ S.hom.app (Fp.obj F) ≫ Fj'.map (Cip.inv.app F)
      = (Fu.map (Cjp.hom.app F) ≫ Cuj.inv.app (Fp.obj F)) ≫ pc.hom.app (Fp.obj F) ≫
          (Cj'i.hom.app (Fp.obj F) ≫ Fj'.map (Cip.inv.app F)) := by
        rw [hS]; simp only [Category.assoc]
    _ = Cu_jp.inv.app F ≫ eqToHom e1 ≫ (Cuj_p.hom.app F ≫ pc.hom.app (Fp.obj F) ≫ Cj'i_p.inv.app F) ≫
          eqToHom e2'.symm ≫ Cj'_ip.hom.app F := by
        rw [P1, P3]; simp only [Category.assoc]
    _ = (Cu_jp.inv.app F ≫ eqToHom e) ≫ Cj'_ip.hom.app F := by
        rw [hC, eqToHom_trans_assoc, eqToHom_trans_assoc]; simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4f_paste {U P Q U' P' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Q) (i : P' ⟶ P) (u : U' ⟶ U)
    (j' : U' ⟶ P') (w : u ≫ j = j' ≫ i) (F : SmallEtaleAbelianSheaf Q)
    (h : u ≫ j ≫ p = j' ≫ i ≫ p) (mc : (PB u).obj ((PB (j ≫ p)).obj F) ⟶ (PB (j' ≫ i ≫ p)).obj F)
    (hmc : mc = (C u (j ≫ p)).inv.app F ≫ eqToHom (congrArg (fun m ↦ (PB m).obj F) h)) :
    (PB u).map ((C j p).hom.app F) ≫ (sqPullIso j i j' u w.symm).hom.app ((PB p).obj F) ≫
        (PB j').map ((C i p).inv.app F) = mc ≫ (C j' (i ≫ p)).hom.app F :=
  q4f_paste_abs (sqPullIso_hom_app j i j' u w.symm ((PB p).obj F)) (q4f_assoc u j p F) (q4f_assoc j' i p F)
    (q4f_congr w.symm.symm p F) hmc

set_option backward.isDefEq.respectTransparency.types false in

private theorem q4f_square {U P Q U' P' : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Q)
    (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [IsOpenImmersion j'] [hE : Etale j'] (hJ : IsPullback u j' j i)
    (F : SmallEtaleAbelianSheaf Q) (mc : (PB u).obj ((PB (j ≫ p)).obj F) ⟶ (PB (j' ≫ i ≫ p)).obj F)
    (hmc : (PB u).map ((C j p).hom.app F) ≫ (sqPullIso j i j' u hJ.w.symm).hom.app ((PB p).obj F) ≫
        (PB j').map ((C i p).inv.app F) = mc ≫ (C j' (i ≫ p)).hom.app F) :
    (shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫ (shriek j').map mc ≫
        (FS j' (i ≫ p)).app F =
      (PB i).map ((FS j p).app F) ≫ (C i p).inv.app F := by
  obtain rfl : hE = AlgebraicGeometry.Etale.instOfIsOpenImmersion (f := j') := rfl
  have hc := shriekCartesian_counit j i u j' hJ ((PB p).obj F)
  have hn : (PB i).map ((shriek j).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F))) ≫
      (shriekCartesianIso j i u j' hJ).hom.app ((restr j).obj ((PB p).obj F)) =
      (shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫ (shriek j').map ((PB u).map
        ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F))) :=
    (shriekCartesianIso j i u j' hJ).hom.naturality _
  have he : (shriekAdj j').counit.app ((PB i).obj ((PB p).obj F)) ≫ (C i p).inv.app F =
      (shriek j').map ((restr j').map ((C i p).inv.app F)) ≫ (shriekAdj j').counit.app ((PB (i ≫ p)).obj F) :=
    ((shriekAdj j').counit.naturality ((C i p).inv.app F)).symm
  have hinv : (PB u).map ((restrIsoPullback j).inv.app ((PB p).obj F)) ≫
      (restrCartesianMate j i u j' hJ).app ((PB p).obj F) =
      (sqPullIso j i j' u hJ.w.symm).hom.app ((PB p).obj F) ≫
        (restrIsoPullback j').inv.app ((PB i).obj ((PB p).obj F)) := by
    rw [← cancel_mono ((restrIsoPullback j').hom.app ((PB i).obj ((PB p).obj F))), Category.assoc,
      restrCartesianMate_eq_sqPullIso, ← Functor.map_comp_assoc]
    simp
  have hnat : (restrIsoPullback j').inv.app ((PB i).obj ((PB p).obj F)) ≫ (restr j').map ((C i p).inv.app F) =
      (PB j').map ((C i p).inv.app F) ≫ (restrIsoPullback j').inv.app ((PB (i ≫ p)).obj F) :=
    ((restrIsoPullback j').inv.naturality ((C i p).inv.app F)).symm
  have hcoef : (PB u).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
      (restrCartesianMate j i u j' hJ).app ((PB p).obj F) ≫ (restr j').map ((C i p).inv.app F) =
      mc ≫ (C j' (i ≫ p)).hom.app F ≫ (restrIsoPullback j').inv.app ((PB (i ≫ p)).obj F) := by
    rw [Functor.map_comp, Category.assoc, reassoc_of% hinv, hnat, reassoc_of% hmc]
  have hJ' := congrArg (shriek j').map hcoef
  rw [q4f_forgetSupport_app, q4f_forgetSupport_app, (PB i).map_comp, Category.assoc, ← hc]
  simp only [Category.assoc]
  rw [reassoc_of% hn, he]
  simp only [Functor.map_comp, Category.assoc] at hJ' ⊢
  rw [reassoc_of% hJ']

set_option backward.isDefEq.respectTransparency.types false in

private theorem q4f_aux {X Q P Q' X' : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (r : Q' ⟶ Q) [IsFinite r] (j' : X' ⟶ Q') [IsOpenImmersion j'] [hE : Etale j']
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P) (F : SmallEtaleAbelianSheaf P)
    (c : (PB r).obj ((shriek j).obj ((PB (j ≫ p)).obj F)) ⟶ (shriek j').obj ((PB (j' ≫ r ≫ p)).obj F))
    (hc5 : c ≫ (FS j' (r ≫ p)).app F = (PB r).map ((FS j p).app F) ≫ (C r p).inv.app F)
    (τ : FibPt (r ≫ p) s) :
    (Scheme.pointSmallEtale s).sheafFiber.map
        ((smallEtalePushforward p).map
            ((smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j).obj ((PB (j ≫ p)).obj F)) ≫
              (smallEtalePushforward r).map c) ≫
          (smallEtalePushforwardComp r p).hom.app ((shriek j').obj ((PB (j' ≫ r ≫ p)).obj F))) ≫
        supportedStalkComponent j' (r ≫ p) s F τ =
      supportedStalkComponent j p s F ⟨τ.val ≫ r, (Category.assoc _ _ _).trans τ.property⟩ := by
  obtain rfl : hE = AlgebraicGeometry.Etale.instOfIsOpenImmersion (f := j') := rfl
  have h1 := stalkMap_comp r p s τ ((shriek j').obj ((PB (j' ≫ r ≫ p)).obj F))
  have h2 := WeilConjectures.CurveTrace.finiteStalkMap_naturality p s
    ((smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j).obj ((PB (j ≫ p)).obj F)) ≫
      (smallEtalePushforward r).map c) ⟨τ.val ≫ r, (Category.assoc _ _ _).trans τ.property⟩
  have h3 := WeilConjectures.CurveTrace.finiteStalkMap_naturality r (τ.val ≫ r) c ⟨τ.val, rfl⟩
  have h4 := unit_stalkMap r τ.val ((shriek j).obj ((PB (j ≫ p)).obj F))
  have h6 := (sheafFiberPullbackIso r τ.val).hom.naturality ((FS j p).app F)
  have h7 := componentIso_comp r p s τ F
  simp only [Functor.comp_obj, Functor.comp_map] at h6 h7
  have h8 : (sheafFiberPullbackIso r τ.val).hom.app ((PB p).obj F) ≫
      (Scheme.pointSmallEtale τ.val).sheafFiber.map ((C r p).inv.app F) ≫
        (componentIso (r ≫ p) s F τ).hom =
      (componentIso p s F ⟨τ.val ≫ r, (Category.assoc _ _ _).trans τ.property⟩).hom := by
    rw [← cancel_epi (componentIso p s F ⟨τ.val ≫ r, (Category.assoc _ _ _).trans τ.property⟩).inv,
      ← reassoc_of% h7]
    simp [← Functor.map_comp]
  dsimp only [supportedStalkComponent, Functor.comp_obj]
  rw [Functor.map_comp, Category.assoc, reassoc_of% h1, reassoc_of% h2, Functor.map_comp,
    Category.assoc ((Scheme.pointSmallEtale (τ.val ≫ r)).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j).obj ((PB (j ≫ p)).obj F)))),
    reassoc_of% h3, reassoc_of% h4]
  congr 1
  rw [← Functor.map_comp_assoc, hc5, Functor.map_comp, Category.assoc, ← reassoc_of% h6, h8]

private theorem q4f_rho {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (F : SmallEtaleAbelianSheaf P) :
    reducedTransferCoeff j p F =
      (smallEtalePushforward p).map
          ((smallEtalePullbackPushforwardAdjunction (reductionInclusion Q)).unit.app
              ((shriek j).obj ((PB (j ≫ p)).obj F)) ≫
            (smallEtalePushforward (reductionInclusion Q)).map
              ((shriekCartesianIso j (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
                  (IsPullback.of_hasPullback j (reductionInclusion Q))).hom.app ((PB (j ≫ p)).obj F) ≫
                (shriek (reducedOpenMap j)).map (reducedModelCoeff j p F))) ≫
        (smallEtalePushforwardComp (reductionInclusion Q) p).hom.app
          ((shriek (reducedOpenMap j)).obj ((PB (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).obj F)) :=
  rfl

private theorem q4f_h {X Q P : Scheme.{0}} (j : X ⟶ Q) (p : Q ⟶ P) :
    reducedSourceMap j ≫ j ≫ p = reducedOpenMap j ≫ reductionInclusion Q ≫ p :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p)
    (IsPullback.of_hasPullback j (reductionInclusion Q)).w).trans (Category.assoc _ _ _))

private theorem q4f_rmc {X Q P : Scheme.{0}} (j : X ⟶ Q) (p : Q ⟶ P) (F : SmallEtaleAbelianSheaf P)
    (h : reducedSourceMap j ≫ j ≫ p = reducedOpenMap j ≫ reductionInclusion Q ≫ p) :
    reducedModelCoeff j p F =
      (C (reducedSourceMap j) (j ≫ p)).inv.app F ≫ eqToHom (congrArg (fun m ↦ (PB m).obj F) h) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4f_h5 {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (F : SmallEtaleAbelianSheaf P) :
    ((shriekCartesianIso j (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
        (IsPullback.of_hasPullback j (reductionInclusion Q))).hom.app ((PB (j ≫ p)).obj F) ≫
      (shriek (reducedOpenMap j)).map (reducedModelCoeff j p F)) ≫
        (FS (reducedOpenMap j) (reductionInclusion Q ≫ p)).app F =
    (PB (reductionInclusion Q)).map ((FS j p).app F) ≫ (C (reductionInclusion Q) p).inv.app F := by
  rw [Category.assoc (f := (shriekCartesianIso j (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
    (IsPullback.of_hasPullback j (reductionInclusion Q))).hom.app ((PB (j ≫ p)).obj F))]
  exact q4f_square j p (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
    (IsPullback.of_hasPullback j (reductionInclusion Q)) F (reducedModelCoeff j p F)
    (q4f_paste j p (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
      (CommSq.w (f := reducedSourceMap j) (g := reducedOpenMap j)
        (IsPullback.toCommSq (fst := reducedSourceMap j) (snd := reducedOpenMap j)
          (IsPullback.of_hasPullback j (reductionInclusion Q)))) F (q4f_h j p) _ (q4f_rmc j p F (q4f_h j p)))

private theorem q4f_pt {X Q P : Scheme.{0}} (j : X ⟶ Q) (p : Q ⟶ P) {Ω : Type} [Field Ω]
    (s : Spec (.of Ω) ⟶ P) (t : FibPt (j ≫ p) s) :
    (reducedFibPtEquiv j p s t).val ≫ reducedOpenMap j ≫ reductionInclusion Q = t.val ≫ j := by
  change pullback.lift t.val (reducedLift (t.val ≫ j)) (reducedLift_fac _).symm ≫ _ = _
  rw [pullback.lift_snd_assoc, reducedLift_fac]

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction to the reduced model preserves the supported stalk components -/
theorem _root_.solution {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    [IsFinite p] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P) (F : SmallEtaleAbelianSheaf P)
    (t : FibPt (j ≫ p) s) :
    (Scheme.pointSmallEtale s).sheafFiber.map (reducedTransferCoeff j p F) ≫
        supportedStalkComponent (reducedOpenMap j) (reductionInclusion Q ≫ p) s F
          ⟨(reducedFibPtEquiv j p s t).val ≫ reducedOpenMap j, by
            rw [Category.assoc, (reducedFibPtEquiv j p s t).property]⟩ =
      supportedStalkComponent j p s F ⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩ := by
  rw [q4f_rho, q4f_aux j p (reductionInclusion Q) (reducedOpenMap j) s F _ (q4f_h5 j p F)]
  congr 2
  exact (Category.assoc _ _ _).trans (q4f_pt j p s t)

end WeilConjectures.CurveTrace.Nonreduced
end

end
