-- Prove2me | solution 1 for WeilConjectures.Etale.pushforwardIso_unit_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:33:12.049642+00:00
-- url     : https://prove2.me/submissions/2dbd8627-a21a-4187-8891-8f7564d8623a

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_6c.hex_5b.Def_WeilConjectures_PoincareDuality_TraceFKEtaleAugmentationAdjunctionCore
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pushforwardIso_unit_const`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting

theorem restr_map_app {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B : SmallEtaleAbelianSheaf X} (α : A ⟶ B) (W : U.Etale) :
    ((restr j).map α).hom.app (op W) = α.hom.app (op ((etaleMap j).obj W)) := rfl

theorem restr_obj_map {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (A : SmallEtaleAbelianSheaf X) {V W : U.Etale} (a : V ⟶ W) :
    ((restr j).obj A).obj.map a.op = A.obj.map ((etaleMap j).map a).op := rfl

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting2

section Geom

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

open CoefficientComplex

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

open CoefficientComplex

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (cAdjX)
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso pullbackEquivOfIso pullbackCongr pullbackCongr_constIso shriekEqIso)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem etaleAug_mate_readback {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (M : Ab.{1}) :
    (shriekAdj j).homEquiv _ _ (etaleAug j M) = (restrConstIso j M).inv := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  rw [Adjunction.homEquiv_counit]
  rfl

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
open WeilConjectures.TraceFormula.Additivity (pullbackEquivOfIso shriekIsoOfIso shriekEqIso)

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)
open WeilConjectures.CurveTrace.PullbackCoh (restr_map_app)
open WeilConjectures.PoincareDuality.TraceFK (restrConstIso restrConstIso_cst etaleAug etaleAug_mate_readback shriekIsoOfIso_const_aug)
open WeilConjectures.HigherDirectImage.Sp (cAdjX)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

private def ucZeta {S X : Scheme.{0}} (e : S ≅ X) : smallEtaleBaseChange e.inv ≅ etaleMap e.hom :=
  NatIso.ofComponents
    (fun T => (MorphismProperty.Over.isoMk
      { hom := pullback.lift (𝟙 T.left) (T.hom ≫ e.hom) (by simp)
        inv := pullback.fst T.hom e.inv
        hom_inv_id := by simp
        inv_hom_id := by
          apply pullback.hom_ext
          · simp
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
            rw [pullback.condition_assoc, e.inv_hom_id, Category.comp_id] }
      (by simp) : (etaleMap e.hom).obj T ≅ (smallEtaleBaseChange e.inv).obj T).symm)
    (by
      intro T T' φ
      apply MorphismProperty.Over.Hom.ext
      erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
      erw [ShriekFin.bcMap_left]
      simp)

private def ucKappa {S X : Scheme.{0}} (e : S ≅ X) : PF e.inv ≅ restr e.hom :=
  Functor.sheafPushforwardContinuousIso (ucZeta e) Ab.{1} (smallEtaleSiteTopology S) (smallEtaleSiteTopology X)

private theorem ucKappa_hom_sec {S X : Scheme.{0}} (e : S ≅ X) (G : SmallEtaleAbelianSheaf X) (T : S.Etale) :
    ((ucKappa e).hom.app G).hom.app (op T) = G.obj.map ((ucZeta e).inv.app T).op := rfl

private theorem ui_counit_sec {A B : Scheme.{0}} (q : A ⟶ B) [IsOpenImmersion q]
    (F : SmallEtaleAbelianSheaf A) (V : A.Etale) :
    ((restrAdj q).counit.app F).hom.app (op V) = F.obj.map ((etaleMapAdj q).unit.app V).op := rfl

set_option maxHeartbeats 300000 in

private theorem ui_S2 {S X : Scheme.{0}} (e : S ≅ X) (H : SmallEtaleAbelianSheaf S) :
    (PC e.hom e.inv).hom.app H ≫ (eqToHom (congrArg smallEtalePushforward e.hom_inv_id)).app H ≫
        (smallEtalePushforwardId S).hom.app H =
      (ucKappa e).hom.app ((PF e.hom).obj H) ≫ (restrAdj e.hom).counit.app H := by
  ext T : 3
  obtain ⟨T⟩ := T
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ucKappa_hom_sec, ui_counit_sec]
  rw [smallEtalePushforwardComp_hom_app_app, smallEtalePushforward_eqToHom_app_app,
    smallEtalePushforwardId_hom_app_app]
  change H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _ = H.obj.map _ ≫ H.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  apply pullback.hom_ext
  · simp [ucZeta]
    apply pullback.hom_ext <;> (erw [ShriekFin.etaleUnit_left, ShriekFin.bcMap_left]; simp)
  · simp [ucZeta]
    erw [ShriekFin.etaleUnit_left, ShriekFin.bcMap_left]
    simp
  all_goals exact e.hom_inv_id

private theorem ui_C {S X : Scheme.{0}} (e : S ≅ X) (M : Ab.{1}) :
    (restrConstIso e.hom M).inv ≫ (restr e.hom).map
      (((shriekIsoOfIso e).app (const S M) ≪≫ constIso e.inv M).inv ≫
        (ShriekFin.clopenIso e.hom).hom.app (const S M)) =
      (ShriekFin.rho e.hom).inv.app (const S M) := by
  set u := (shriekIsoOfIso e).app (const S M) ≪≫ constIso e.inv M
  have hu : u.hom = etaleAug e.hom M := shriekIsoOfIso_const_aug e M
  have h1 : (shriekAdj e.hom).homEquiv _ _
      (u.hom ≫ u.inv ≫ (ShriekFin.clopenIso e.hom).hom.app (const S M)) =
      (shriekAdj e.hom).homEquiv _ _ ((ShriekFin.alpha e.hom).app (const S M)) := by
    rw [Iso.hom_inv_id_assoc]; rfl
  rw [Adjunction.homEquiv_naturality_right, hu, etaleAug_mate_readback, ShriekFin.alpha_app_eq] at h1
  exact h1.trans (((shriekAdj e.hom).homEquiv _ _).apply_symm_apply _)

private theorem ui_S3 {S X : Scheme.{0}} (e : S ≅ X) (M : Ab.{1}) :
    (restrAdj e.inv).unit.app (const S M) ≫ (ucKappa e).hom.app ((restr e.inv).obj (const S M)) ≫
      (restr e.hom).map (restrConstIso e.inv M).hom ≫ (restrConstIso e.hom M).hom = 𝟙 (const S M) := by
  apply ((cAdjX S).homEquiv M _).injective
  ext x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hu : ((cAdjX S).unit.app M) x = cst M (termObj S) x := rfl
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, ConcreteCategory.comp_apply]
  have hsec : ∀ {F G : SmallEtaleAbelianSheaf S} (f : F ⟶ G),
      ((sheafSections (smallEtaleSiteTopology S) Ab.{1}).obj (op (termObj S))).map f =
        f.hom.app (op (termObj S)) := fun _ => rfl
  simp only [hsec]
  erw [hu]
  erw [cst_map]
  rw [ucKappa_hom_sec, WeilConjectures.CurveTrace.PullbackCoh.restr_obj_map]
  erw [cst_map]
  rw [restr_map_app]
  exact (congrArg (ConcreteCategory.hom ((restrConstIso e.hom M).hom.hom.app (op (termObj S))))
    (restrConstIso_cst e.inv M ((etaleMap e.hom).obj (termObj S)) x)).trans
      (restrConstIso_cst e.hom M (termObj S) x)

/-- A composite of canonical identifications along an isomorphism of schemes is the identity on constant sheaves -/
theorem _root_.solution {S X : Scheme.{0}} (e : S ≅ X) (M : Ab.{1}) :
    (smallEtalePullbackPushforwardAdjunction e.inv).unit.app (const S M) ≫
      (smallEtalePushforward e.inv).map ((constIso e.inv M).hom ≫
        ((shriekIsoOfIso e).app (const S M) ≪≫ constIso e.inv M).inv ≫
        (ShriekFin.clopenIso e.hom).hom.app (const S M)) ≫
      (smallEtalePushforwardComp e.hom e.inv).hom.app (const S M) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj (const S M)) e.hom_inv_id) ≫
      (smallEtalePushforwardId S).hom.app (const S M) = 𝟙 (const S M) := by
  set v := ((shriekIsoOfIso e).app (const S M) ≪≫ constIso e.inv M).inv ≫
    (ShriekFin.clopenIso e.hom).hom.app (const S M)
  have hA := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj e.inv)
    (smallEtalePullbackPushforwardAdjunction e.inv) (const S M)
  have hE : eqToHom (congrArg (fun f => (smallEtalePushforward f).obj (const S M)) e.hom_inv_id) =
      (eqToHom (congrArg smallEtalePushforward e.hom_inv_id)).app (const S M) := by
    simp [eqToHom_app]
  have hc : ((restrAdj e.inv).leftAdjointUniq (smallEtalePullbackPushforwardAdjunction e.inv)).hom.app (const S M) ≫
      (constIso e.inv M).hom ≫ v =
      (restrConstIso e.inv M).hom ≫ v := by
    rw [← Category.assoc]; rfl
  rw [hE, ui_S2, ← hA, Category.assoc, ← Functor.map_comp_assoc, hc]
  rw [reassoc_of% ((ucKappa e).hom.naturality ((restrConstIso e.inv M).hom ≫ v))]
  have hv : (restr e.hom).map v ≫ (restrAdj e.hom).counit.app (const S M) = (restrConstIso e.hom M).hom := by
    rw [← cancel_epi (restrConstIso e.hom M).inv, ← Category.assoc, ui_C, Iso.inv_hom_id]
    exact (ShriekFin.rho e.hom).inv_hom_id_app (const S M)
  rw [Functor.map_comp, Category.assoc, hv]
  exact ui_S3 e M

end WeilConjectures.Etale
end

end
