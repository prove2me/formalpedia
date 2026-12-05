-- Prove2me | solution 1 for WeilConjectures.Etale.openCounitLevels_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:55.405037+00:00
-- url     : https://prove2.me/submissions/2072bb51-91e1-4d1e-b9a5-cd37ebf8bc8a

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openCounitLevels_baseChange`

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

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem constIso_comp_inv (A : Ab.{1}) :
    (constIso f A).inv ≫ (smallEtalePullback f).map (constIso g A).inv =
      (constIso (f ≫ g) A).inv ≫ (smallEtalePullbackComp f g).hom.app (const Z A) := by
  exact (WeilConjectures.Etale.constIso_comp_inv g f A).symm

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem constIso_comp_hom {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Ab.{1}) :
    (smallEtalePullback f).map (constIso g A).hom ≫ (constIso f A).hom =
      (smallEtalePullbackComp f g).inv.app (const Z A) ≫ (constIso (f ≫ g) A).hom := by
  have e := WeilConjectures.CurveTrace.constIso_comp_inv f g A
  rw [← cancel_epi ((smallEtalePullbackComp f g).hom.app (const Z A)), Iso.hom_inv_id_app_assoc]
  rw [← cancel_epi (constIso (f ≫ g) A).inv, Iso.inv_hom_id, ← reassoc_of% e,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

end WeilConjectures.CurveTrace.ConstantBaseChange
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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem k_kappa (ℓ : ℕ) [Fact ℓ.Prime] {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ν : ℕ) :
    (openCounitLevels ℓ ι).app ν =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (smallEtalePushforwardId X).hom.app ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (shriek ι).map ((smallEtalePullbackConstantIso ι).inv.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        (shriek ι).map ((restrIsoPullback ι).inv.app (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
        (shriekAdj ι).counit.app (const X ((CurveTr.Lseq ℓ).obj ν)) := by
  simp only [openCounitLevels, openCounitConst, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp, Category.comp_id, Functor.comp_obj, Functor.id_obj, Category.assoc]

private theorem k_kappa' (ℓ : ℕ) [Fact ℓ.Prime] {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ν : ℕ) :
    (openCounitLevels ℓ ι).app ν =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek ι).obj (const W ((CurveTr.Lseq ℓ).obj ν))) ≫
        (smallEtalePushforwardId X).hom.app ((shriek ι).obj (const W ((CurveTr.Lseq ℓ).obj ν))) ≫
        (shriek ι).map ((smallEtalePullbackConstantIso ι).inv.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        (shriek ι).map ((restrIsoPullback ι).inv.app (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
        (shriekAdj ι).counit.app (const X ((CurveTr.Lseq ℓ).obj ν)) :=
  k_kappa ℓ ι ν

private theorem rk_site_square {S S' : Scheme.{0}} {u : S' ⟶ S} (H : IsPullback u (𝟙 S') (𝟙 S) u)
    (W : S.Etale) :
    pullback.lift (𝟙 (pullback W.hom u)) (pullback.snd W.hom u) (by simp) ≫ bcTauLeft H W.hom =
      pullback.lift (pullback.fst W.hom u ≫ pullback.lift (𝟙 W.left) W.hom (by simp))
        (pullback.snd W.hom u) (by simp only [Category.assoc, pullback.lift_snd]; exact pullback.condition) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]
      exact (Category.comp_id _).symm
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]
      exact pullback.condition.symm
  · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rk_bcTheta_id_square {S S' : Scheme.{0}} {u : S' ⟶ S}
    (H : IsPullback u (𝟙 S') (𝟙 S) u) (Y : SmallEtaleAbelianSheaf S') :
    (bcTheta H).app Y ≫ (smallEtalePushforward u).map ((smallEtalePushforwardId S').hom.app Y) =
      (smallEtalePushforwardId S).hom.app ((smallEtalePushforward u).obj Y) := by
  ext : 1
  ext : 1
  funext V
  let W : S.Etale := V.unop
  change ((bcTheta H).app Y).hom.app (op W) ≫
      ((smallEtalePushforward u).map ((smallEtalePushforwardId S').hom.app Y)).hom.app (op W) =
    ((smallEtalePushforwardId S).hom.app ((smallEtalePushforward u).obj Y)).hom.app (op W)
  rw [bcTheta_app, smallEtalePushforward_map_app, smallEtalePushforwardId_hom_app_app,
    smallEtalePushforwardId_hom_app_app]
  change Y.obj.map _ ≫ Y.obj.map _ = Y.obj.map ((smallEtaleBaseChange u).map _).op
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  apply MorphismProperty.Over.Hom.ext
  exact rk_site_square H W

private theorem rk_core_abstract {𝒟 : Type*} [Category* 𝒟]
    {a b b2 c d x : 𝒟} {η1 : a ⟶ b} {ULm : b ⟶ b2} {pG : a ⟶ x} {ηG : x ⟶ b2}
    {Fη : a ⟶ c} {θ : c ⟶ d} {Ubc : b ⟶ d} {Upi : d ⟶ b2} {pU : c ⟶ b2}
    (hη : pG ≫ ηG = η1 ≫ ULm) (hT : Fη ≫ θ = η1 ≫ Ubc) (hθ : θ ≫ Upi = pU)
    (hP : Fη ≫ pU = pG ≫ ηG) :
    η1 ≫ ULm = η1 ≫ Ubc ≫ Upi := by
  rw [← hη, ← reassoc_of% hT, hθ, hP]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rk_bcMap_id_square {S S' : Scheme.{0}} {u : S' ⟶ S}
    (H : IsPullback u (𝟙 S') (𝟙 S) u) (G : SmallEtaleAbelianSheaf S) :
    (smallEtalePullback u).map ((smallEtalePushforwardId S).hom.app G) =
      (bcMap H).app G ≫ (smallEtalePushforwardId S').hom.app ((smallEtalePullback u).obj G) := by
  apply ((smallEtalePullbackPushforwardAdjunction u).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have hη : (smallEtalePushforwardId S).hom.app G ≫
      (smallEtalePullbackPushforwardAdjunction u).unit.app G =
        (smallEtalePullbackPushforwardAdjunction u).unit.app ((smallEtalePushforward (𝟙 S)).obj G) ≫
          (smallEtalePushforward u).map
            ((smallEtalePullback u).map ((smallEtalePushforwardId S).hom.app G)) :=
    (smallEtalePullbackPushforwardAdjunction u).unit.naturality ((smallEtalePushforwardId S).hom.app G)
  have hT := bcMap_transpose H G
  have hθ := rk_bcTheta_id_square H ((smallEtalePullback u).obj G)
  have hP : (smallEtalePushforward (𝟙 S)).map ((smallEtalePullbackPushforwardAdjunction u).unit.app G) ≫
      (smallEtalePushforwardId S).hom.app
        ((smallEtalePushforward u).obj ((smallEtalePullback u).obj G)) =
        (smallEtalePushforwardId S).hom.app G ≫ (smallEtalePullbackPushforwardAdjunction u).unit.app G :=
    (smallEtalePushforwardId S).hom.naturality ((smallEtalePullbackPushforwardAdjunction u).unit.app G)
  exact rk_core_abstract hη hT hθ hP

private theorem k_bc {X X' : Scheme.{0}} {vX : X' ⟶ X} (hP : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (G : SmallEtaleAbelianSheaf X) :
    (bcMap hP).app G ≫ (smallEtalePushforwardId X').hom.app ((smallEtalePullback vX).obj G) =
      (smallEtalePullback vX).map ((smallEtalePushforwardId X).hom.app G) :=
  (rk_bcMap_id_square hP G).symm

private theorem k_csq {W X W' X' : Scheme.{0}} (ι : W ⟶ X) (ι' : W' ⟶ X') {vW : W' ⟶ W} {vX : X' ⟶ X}
    (hw : ι' ≫ vX = vW ≫ ι) (L : Ab.{1}) :
    (smallEtalePullback vW).map (constIso ι L).inv ≫
      (WeilConjectures.TraceFormula.Additivity.sqPullIso ι vX ι' vW hw).hom.app (const X L) ≫
      (smallEtalePullback ι').map (constIso vX L).hom =
    (constIso vW L).hom ≫ (constIso ι' L).inv := by
  have h1 := WeilConjectures.CurveTrace.ConstantBaseChange.constIso_comp_hom vW ι L
  have h2 := WeilConjectures.CurveTrace.ConstantBaseChange.constIso_comp_hom ι' vX L
  have h3 := WeilConjectures.TraceFormula.Additivity.pullbackCongr_constIso hw.symm L
  have h1' : (smallEtalePullback vW).map (constIso ι L).inv ≫ (smallEtalePullbackComp vW ι).inv.app (const X L) =
      (constIso vW L).hom ≫ (constIso (vW ≫ ι) L).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← h1, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h2' : (smallEtalePullbackComp ι' vX).hom.app (const X L) ≫ (smallEtalePullback ι').map (constIso vX L).hom =
      (constIso (ι' ≫ vX) L).hom ≫ (constIso ι' L).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h2, Iso.hom_inv_id_app_assoc]
  rw [WeilConjectures.TraceFormula.Additivity.sqPullIso_hom, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc, h2', reassoc_of% h1', reassoc_of% h3, Iso.inv_hom_id_assoc]

private theorem k_const {W X W' X' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X')
    [IsOpenImmersion ι'] {vW : W' ⟶ W} {vX : X' ⟶ X} (hJ : IsPullback vW ι' ι vX) (L : Ab.{1}) :
    (smallEtalePullback vW).map ((smallEtalePullbackConstantIso ι).inv.app L ≫
        (restrIsoPullback ι).inv.app (const X L)) ≫
      (WeilConjectures.Etale.TraceFlat.restrCartesianMate ι vX vW ι' hJ).app (const X L) ≫
      (restr ι').map (constIso vX L).hom =
    (constIso vW L).hom ≫ (smallEtalePullbackConstantIso ι').inv.app L ≫
      (restrIsoPullback ι').inv.app (const X' L) := by
  rw [← cancel_mono ((restrIsoPullback ι').hom.app (const X' L))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [(restrIsoPullback ι').hom.naturality,
    reassoc_of% (WeilConjectures.Etale.TraceFlat.restrCartesianMate_eq_sqPullIso ι vX vW ι' hJ
      (const X L))]
  rw [Functor.map_comp_assoc, ← Functor.map_comp_assoc (smallEtalePullback vW)
    ((restrIsoPullback ι).inv.app (const X L)), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact k_csq ι ι' hJ.w.symm L

private theorem k_abs {𝒞 : Type*} [Category* 𝒞] {A0 A1 A2 A3 B1 B2 B3 B4 : 𝒞}
    (pg : A0 ⟶ A1) (pe : A1 ⟶ A2) (cI : A2 ⟶ A3) (scF : A0 ⟶ B1) (scR : A1 ⟶ B2) (sg : B1 ⟶ B2)
    (sm : B2 ⟶ B3) (e1 : B3 ⟶ A2) (sr : B3 ⟶ B4) (e' : B4 ⟶ A3) (k : B1 ⟶ B4)
    (hN : pg ≫ scR = scF ≫ sg) (hC : scR ≫ sm ≫ e1 = pe) (hE : e1 ≫ cI = sr ≫ e')
    (hK : sg ≫ sm ≫ sr = k) : pg ≫ pe ≫ cI = scF ≫ k ≫ e' := by
  rw [← hC, ← hK]
  simp only [Category.assoc]
  rw [hE, reassoc_of% hN]

/-- The open counit commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {W X W' X' : Scheme.{0}}
    (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X') [IsOpenImmersion ι'] {vW : W' ⟶ W} {vX : X' ⟶ X}
    (hJ : IsPullback vW ι' ι vX) (hP : IsPullback vX (𝟙 X') (𝟙 X) vX) (ν : ℕ) :
    (smallEtalePullback vX).map ((openCounitLevels ℓ ι).app ν) ≫ (constIso vX ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ ι (𝟙 X) ι' (𝟙 X') hJ hP 0).app ν ≫ (openCounitLevels ℓ ι').app ν := by
  set L := (CurveTr.Lseq ℓ).obj ν
  set F := (CurveTr.Dsh ℓ W).obj ν
  rw [higherShriekBaseChangeLevels_app, higherShriekBaseChange_app, k_kappa ℓ ι ν, k_kappa' ℓ ι' ν]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map]
  rw [(higherDirectImageZeroIso (𝟙 X')).hom.naturality_assoc]
  erw [(higherDirectImageZeroIso (𝟙 X')).hom.naturality_assoc ((shriekCartesianIso ι vX vW ι' hJ).hom.app F)]
  erw [reassoc_of% (WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero hP (F := (shriek ι).obj F))]
  erw [(smallEtalePushforwardId X').hom.naturality_assoc ((shriek ι').map (constIso vW L).hom)]
  erw [(smallEtalePushforwardId X').hom.naturality_assoc ((shriekCartesianIso ι vX vW ι' hJ).hom.app F)]
  erw [reassoc_of% (k_bc hP ((shriek ι).obj F))]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have hN := (shriekCartesianIso ι vX vW ι' hJ).hom.naturality
    ((smallEtalePullbackConstantIso ι).inv.app L ≫ (restrIsoPullback ι).inv.app (const X L))
  have hC := WeilConjectures.Etale.TraceFlat.shriekCartesian_counit ι vX vW ι' hJ (const X L)
  have hE := (shriekAdj ι').counit.naturality (constIso vX L).hom
  have hK : (shriek ι').map ((smallEtalePullback vW).map ((smallEtalePullbackConstantIso ι).inv.app L ≫
        (restrIsoPullback ι).inv.app (const X L))) ≫
      (shriek ι').map ((WeilConjectures.Etale.TraceFlat.restrCartesianMate ι vX vW ι' hJ).app
        (const X L)) ≫ (shriek ι').map ((restr ι').map (constIso vX L).hom) =
      (shriek ι').map ((constIso vW L).hom ≫ (smallEtalePullbackConstantIso ι').inv.app L ≫
        (restrIsoPullback ι').inv.app (const X' L)) := by
    rw [← k_const ι ι' hJ L]
    simp only [Functor.map_comp]
  have key := k_abs _ _ _ _ _ _ _ _ _ _ _ hN hC hE.symm hK
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc] at key
  exact key

end WeilConjectures.Etale
end

end
