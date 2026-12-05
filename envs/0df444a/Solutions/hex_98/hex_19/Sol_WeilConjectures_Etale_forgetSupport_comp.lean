-- Prove2me | solution 1 for WeilConjectures.Etale.forgetSupport_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:44.897042+00:00
-- url     : https://prove2.me/submissions/0e6226fb-6c2c-4925-8710-a0d2ebc05091

import Mathlib
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
import Theorems.hex_fe.hex_70.Thm_WeilConjectures_Etale_restrIsoPullback_comp
import Theorems.hex_a9.hex_15.Thm_WeilConjectures_Etale_shriekAdj_counit_comp_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.forgetSupport_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transitivity of forgetting supports along a composite of open immersions -/
theorem _root_.solution {W U P Y : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ Y) :
    forgetSupport (ι ≫ j) p =
      (Functor.whiskerRight (eqToHom (congrArg smallEtalePullback (Category.assoc ι j p)) ≫
          (smallEtalePullbackComp ι (j ≫ p)).hom) (shriek (ι ≫ j)) ≫
        Functor.whiskerLeft (smallEtalePullback (j ≫ p) ⋙ smallEtalePullback ι) (shriekCompIso ι j).hom ≫
        (Functor.associator (smallEtalePullback (j ≫ p)) (smallEtalePullback ι) (shriek ι ⋙ shriek j)).hom ≫
        Functor.whiskerLeft (smallEtalePullback (j ≫ p))
          ((Functor.associator (smallEtalePullback ι) (shriek ι) (shriek j)).inv ≫
            Functor.whiskerRight (Functor.whiskerRight (restrIsoPullback ι).inv (shriek ι) ≫ (shriekAdj ι).counit)
              (shriek j) ≫ (shriek j).leftUnitor.hom)) ≫
      forgetSupport j p := by
  ext F : 2
  simp only [forgetSupport, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app, Category.id_comp,
    Category.comp_id, Functor.map_comp, Category.assoc, Functor.comp_obj, Functor.id_obj]
  rw [shriekAdj_counit_comp_app]
  have hPinv : ∀ M : SmallEtaleAbelianSheaf P,
      (restrIsoPullback (ι ≫ j)).inv.app M ≫ (restrCompIso ι j).hom.app M =
        (smallEtalePullbackComp ι j).hom.app M ≫ (restrIsoPullback ι).inv.app ((smallEtalePullback j).obj M) ≫
          (restr ι).map ((restrIsoPullback j).inv.app M) := by
    intro M
    rw [← cancel_epi ((restrIsoPullback (ι ≫ j)).hom.app M), Iso.hom_inv_id_app_assoc]
    have h := NatTrans.congr_app (restrIsoPullback_comp ι j) M
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.comp_obj, Iso.hom_inv_id_app_assoc,
      ← Functor.map_comp, Iso.hom_inv_id_app]
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hA := NatTrans.congr_app
    (congrArg Iso.inv (WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePullbackComp_assoc ι j p)) F
  simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id, Category.assoc, Functor.comp_obj] at hA
  have inner : (smallEtalePullbackComp (ι ≫ j) p).hom.app F ≫
      (restrIsoPullback (ι ≫ j)).inv.app ((smallEtalePullback p).obj F) ≫
        (restrCompIso ι j).hom.app ((smallEtalePullback p).obj F) =
      (eqToHom (congrArg smallEtalePullback (Category.assoc ι j p))).app F ≫
        (smallEtalePullbackComp ι (j ≫ p)).hom.app F ≫
          (restrIsoPullback ι).inv.app ((smallEtalePullback (j ≫ p)).obj F) ≫
            (restr ι).map ((smallEtalePullbackComp j p).hom.app F) ≫
              (restr ι).map ((restrIsoPullback j).inv.app ((smallEtalePullback p).obj F)) := by
    have nr := (restrIsoPullback ι).inv.naturality ((smallEtalePullbackComp j p).hom.app F)
    rw [hPinv, ← reassoc_of% nr, reassoc_of% hA.symm]
    simp only [eqToHom_refl]
    simp only [NatTrans.id_app, Category.id_comp]
  have n1 := (shriekCompIso ι j).hom.naturality ((smallEtalePullbackComp (ι ≫ j) p).hom.app F ≫
    (restrIsoPullback (ι ≫ j)).inv.app ((smallEtalePullback p).obj F))
  have n2 := (shriekCompIso ι j).hom.naturality
    ((eqToHom (congrArg smallEtalePullback (Category.assoc ι j p))).app F ≫
      (smallEtalePullbackComp ι (j ≫ p)).hom.app F)
  have n3 := (shriekAdj ι).counit.naturality ((smallEtalePullbackComp j p).hom.app F ≫
    (restrIsoPullback j).inv.app ((smallEtalePullback p).obj F))
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc, Functor.id_map] at n1 n2 n3
  rw [reassoc_of% n1, reassoc_of% n2]
  have n3' := congrArg (shriek j).map n3
  simp only [Functor.map_comp] at n3'
  rw [← reassoc_of% n3']
  have inner' := congrArg (fun t => (shriek j).map ((shriek ι).map t)) inner
  simp only [Functor.map_comp] at inner' ⊢
  rw [reassoc_of% inner']

end WeilConjectures.Etale
end

end
