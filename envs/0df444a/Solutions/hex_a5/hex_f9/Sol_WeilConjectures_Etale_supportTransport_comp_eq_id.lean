-- Prove2me | solution 1 for WeilConjectures.Etale.supportTransport_comp_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:06.517412+00:00
-- url     : https://prove2.me/submissions/208599ce-7f2c-4e30-b517-1fe34c8e857d

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.supportTransport_comp_eq_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj


end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section Basic

theorem conj_shriekCompIso_inv {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] :
    conjugateEquiv (shriekAdj (j ≫ k)) ((shriekAdj j).comp (shriekAdj k)) (shriekCompIso j k).inv =
      (restrCompIso j k).hom := by
  have h : conjugateEquiv ((shriekAdj j).comp (shriekAdj k)) (shriekAdj (j ≫ k))
      (shriekCompIso j k).hom = (restrCompIso j k).inv := by
    unfold shriekCompIso
    exact (conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)
  rw [← cancel_mono (restrCompIso j k).inv, Iso.hom_inv_id, ← h, conjugateEquiv_comp,
    Iso.hom_inv_id, conjugateEquiv_id]

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting

theorem restrCompIso_hom_app_app {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] (G : SmallEtaleAbelianSheaf Y) (W : U.Etale) :
    ((restrCompIso j k).hom.app G).hom.app (op W) =
      G.obj.map ((etaleMapCompIso j k).inv.app W).op := by
  simp [restrCompIso]
  exact Category.comp_id _

theorem restr_map_app {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B : SmallEtaleAbelianSheaf X} (α : A ⟶ B) (W : U.Etale) :
    ((restr j).map α).hom.app (op W) = α.hom.app (op ((etaleMap j).obj W)) := rfl

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting2

section Geom

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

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
  (F' : Ub' ⟶ Ub')

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem restrCart_hom_app (G : SmallEtaleAbelianSheaf Y) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).hom.app G).hom.app W =
      G.obj.map ((shriekCartesianSiteIso j f p j' H).hom.app W.unop).op := rfl

theorem shriekCart_unit_hom (F : SmallEtaleAbelianSheaf U) :
    (shriekAdj j).unit.app F ≫
      (restr j).map ((smallEtalePullbackPushforwardAdjunction f).unit.app ((shriek j).obj F)) ≫
      (restr j).map ((smallEtalePushforward f).map ((shriekCartesianIso j f p j' H).hom.app F)) ≫
      (restrCartesianPushforwardIso j f p j' H).hom.app ((shriek j').obj ((smallEtalePullback p).obj F)) =
    (smallEtalePullbackPushforwardAdjunction p).unit.app F ≫
      (smallEtalePushforward p).map ((shriekAdj j').unit.app ((smallEtalePullback p).obj F)) := by
  have h := shriekCartesianIso_unit j f p j' H F
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  rw [reassoc_of% h, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)
end

variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}}
  {j : U ⟶ X}
  [Etale j]
  {j₂ : P₂ ⟶ Y₂}
  [Etale j₂]
  {j₁ : P₁ ⟶ Y₁}
  [Etale j₁]

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
open private smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

section Site
variable {X : Scheme.{0}}

theorem baseChangeId_hom_left (V : SmallEtaleSite X) :
    ((smallEtaleBaseChangeIdIso X).hom.app V).left = pullback.fst V.hom (𝟙 X) := by
  simp only [smallEtaleBaseChangeIdIso, Functor.fullyFaithfulCancelRight_hom_app]
  have h := congrArg (fun φ => φ.left) ((Scheme.Etale.forget X).map_preimage
    ((MorphismProperty.Over.pullbackCompForgetIso (𝟙 X)).hom.app V ≫
          Over.pullbackId.hom.app ((Scheme.Etale.forget X).obj V)))
  refine h.trans ?_
  simp [Over.pullbackId, conjugateIsoEquiv, conjugateEquiv_apply_app, Over.mapPullbackAdj, Over.mapId]
  exact Category.id_comp _

theorem pushId_inv_app (G : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite X)ᵒᵖ) :
    ((smallEtalePushforwardId X).inv.app G).hom.app V =
      G.obj.map ((smallEtaleBaseChangeIdIso X).hom.app V.unop).op := rfl

end Site

theorem unit_pullId {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X) :
    (adj (𝟙 X)).unit.app F ≫ (smallEtalePushforward (𝟙 X)).map ((smallEtalePullbackId X).hom.app F) =
      (smallEtalePushforwardId X).inv.app F := by
  have k := unit_conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom F
  have e : conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom =
      (smallEtalePushforwardId X).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  rw [e] at k
  simpa using k.symm

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {Y : Scheme.{0}} (F : SmallEtaleAbelianSheaf Y)

theorem constIso_id_eq (B : Ab.{1}) : constIso (𝟙 Y) B = (smallEtalePullbackId Y).app (const Y B) := by
  ext1
  rw [constIso, smallEtalePullbackConstantIso_id]
  simp

end WeilConjectures.CurveTrace.Godement

open WeilConjectures.CurveTrace.ParallelComponents
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {k : Type}
  [Field k]
  [Finite k]
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k))
  [IsProper c]
  (U : X.Opens)
  {M : Type}
  [AddCommGroup M]
  [Finite M]
  (p : ℕ)
  [Fact p.Prime]
  [CharP k p]

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso restrCartesianPushforwardIso restrCart_hom_app pushId_inv_app baseChangeId_hom_left unit_pullId shriekCart_unit_hom)
open WeilConjectures.CurveTrace.PullbackCoh (conj_shriekCompIso_inv restrCompIso_hom_app_app restr_map_app)
open WeilConjectures.CurveTrace.Godement (constIso_id_eq)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

private theorem site_key {U M P : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (hJ : IsPullback (𝟙 U) i (i ≫ t) t) (Z : SmallEtaleAbelianSheaf P) :
    (restrCompIso i t).hom.app Z ≫ (smallEtalePushforwardId U).inv.app ((restr i).obj ((restr t).obj Z)) =
      (restr (i ≫ t)).map ((restrAdj t).unit.app Z) ≫
        (restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.app ((restr t).obj Z) := by
  ext W : 3
  obtain ⟨W⟩ := W
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, restrCompIso_hom_app_app,
    pushId_inv_app, restr_map_app, restrCart_hom_app]
  change Z.obj.map _ ≫ Z.obj.map _ = Z.obj.map _ ≫ Z.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso, etaleMapCompIso,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, MorphismProperty.Over.isoMk_hom_left,
    MorphismProperty.Over.isoMk_inv_left, etaleMap_map_left, Functor.op_map, Quiver.Hom.unop_op]
  erw [baseChangeId_hom_left]
  change _ = _ ≫ ((etaleMapAdj t).counit.app ((etaleMap (i ≫ t)).obj W)).left
  rw [Iso.refl_inv]
  exact (Category.comp_id _).trans (IsPullback.isoPullback_hom_fst _).symm

private theorem key_transposed {U M P : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (hJ : IsPullback (𝟙 U) i (i ≫ t) t) (F : SmallEtaleAbelianSheaf U) :
    (shriekAdj (i ≫ t)).unit.app F ≫ (restr (i ≫ t)).map ((smallEtalePullbackPushforwardAdjunction t).unit.app ((shriek (i ≫ t)).obj F)) ≫
        (restr (i ≫ t)).map ((smallEtalePushforward t).map ((((shriekCartesianIso (i ≫ t) t (𝟙 U) i hJ).hom.app F) ≫ (shriek i).map ((smallEtalePullbackId U).hom.app F)) ≫ ((shriekAdj t).unit.app ((shriek i).obj F) ≫ (restr t).map ((shriekCompIso i t).inv.app F) ≫ (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)))) ≫
        (restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.app ((smallEtalePullback t).obj ((shriek (i ≫ t)).obj F)) =
      (shriekAdj (i ≫ t)).unit.app F ≫ (restr (i ≫ t)).map ((smallEtalePullbackPushforwardAdjunction t).unit.app ((shriek (i ≫ t)).obj F)) ≫ (restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.app ((smallEtalePullback t).obj ((shriek (i ≫ t)).obj F)) := by
  have E0 := shriekCart_unit_hom (i ≫ t) t (𝟙 U) i hJ F
  have N1 := (restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.naturality ((shriek i).map ((smallEtalePullbackId U).hom.app F) ≫ ((shriekAdj t).unit.app ((shriek i).obj F) ≫ (restr t).map ((shriekCompIso i t).inv.app F) ≫ (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)))
  have N2 := congrArg (smallEtalePushforward (𝟙 U)).map ((shriekAdj i).unit.naturality ((smallEtalePullbackId U).hom.app F))
  have U1 := unit_pullId F
  have N3 := (smallEtalePushforwardId U).inv.naturality ((shriekAdj i).unit.app F ≫ (restr i).map ((shriekAdj t).unit.app ((shriek i).obj F) ≫ (restr t).map ((shriekCompIso i t).inv.app F) ≫ (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)))
  have C1 := unit_conjugateEquiv (shriekAdj (i ≫ t)) ((shriekAdj i).comp (shriekAdj t)) (shriekCompIso i t).inv F
  rw [conj_shriekCompIso_inv] at C1
  have U2 := congrArg (restr (i ≫ t)).map
    (Adjunction.unit_leftAdjointUniq_hom_app (restrAdj t) (smallEtalePullbackPushforwardAdjunction t) ((shriek (i ≫ t)).obj F))
  have N4 := (restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.naturality ((restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F))
  have N5 := (smallEtalePushforwardId U).inv.naturality ((restr i).map ((restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)))
  have SK := site_key i t hJ ((shriek (i ≫ t)).obj F)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj, Adjunction.comp_unit_app,
    Functor.map_comp, Category.assoc] at E0 N1 N2 U1 N3 C1 U2 N4 N5 SK ⊢
  rw [N1, reassoc_of% E0, ← reassoc_of% N2, reassoc_of% U1, ← N3, ← reassoc_of% C1, N5, reassoc_of% SK, ← N4]
  exact congrArg (_ ≫ ·) (U2 =≫ _)

private theorem key_general {U M P : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (hJ : IsPullback (𝟙 U) i (i ≫ t) t) (F : SmallEtaleAbelianSheaf U) :
    ((shriekAdj t).unit.app ((shriek i).obj F) ≫ (restr t).map ((shriekCompIso i t).inv.app F) ≫
        (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)) ≫
      ((shriekCartesianIso (i ≫ t) t (𝟙 U) i hJ).app F ≪≫
        (shriek i).mapIso ((smallEtalePullbackId U).app F)).hom = 𝟙 _ := by
  have hX : ((shriekCartesianIso (i ≫ t) t (𝟙 U) i hJ).app F ≪≫
      (shriek i).mapIso ((smallEtalePullbackId U).app F)).hom ≫
      ((shriekAdj t).unit.app ((shriek i).obj F) ≫ (restr t).map ((shriekCompIso i t).inv.app F) ≫
        (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj F)) = 𝟙 _ := by
    apply (((shriekAdj (i ≫ t)).comp (smallEtalePullbackPushforwardAdjunction t)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply (cancel_mono ((restrCartesianPushforwardIso (i ≫ t) t (𝟙 U) i hJ).hom.app
      ((smallEtalePullback t).obj ((shriek (i ≫ t)).obj F)))).1
    simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc, Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, CategoryTheory.Functor.map_id]
    exact key_transposed i t hJ F
  rw [(Iso.hom_comp_eq_id _).mp hX, Iso.inv_hom_id]

/-- Support coherence for the square $(1_U,i,it,t)$ -/
theorem _root_.solution {U M P : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (hJ : IsPullback (𝟙 U) i (i ≫ t) t) (B : Ab.{1}) :
    (shriekAdj t).unit.app ((shriek i).obj (const U B)) ≫
        (restr t).map ((shriekCompIso i t).inv.app (const U B)) ≫
        (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj (const U B)) ≫
        (shriekCartesianIso (i ≫ t) t (𝟙 U) i hJ).hom.app (const U B) ≫
        (shriek i).map (constIso (𝟙 U) B).hom = 𝟙 _ := by
  have h := key_general i t hJ (const U B)
  rw [constIso_id_eq]
  simpa only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc] using h

end WeilConjectures.Etale
end

end
