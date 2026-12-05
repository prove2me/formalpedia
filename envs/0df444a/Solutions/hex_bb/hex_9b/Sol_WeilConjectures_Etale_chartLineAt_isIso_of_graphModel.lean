-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_isIso_of_graphModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:59:45.234214+00:00
-- url     : https://prove2.me/submissions/6cb0ff02-6a65-467f-9777-47ae2b8ff294

import Mathlib
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_67.hex_45.Thm_WeilConjectures_CurveTrace_Nonreduced_chartCoeff_shriek_transferCoeff
import Theorems.hex_32.hex_8d.Thm_WeilConjectures_CurveTrace_Nonreduced_curveTrace_transfer
import Theorems.hex_96.hex_57.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_surjective
import Theorems.hex_a2.hex_ca.Thm_WeilConjectures_CurveTrace_Nonreduced_nonreduced_curve_trace_construction
import Theorems.hex_13.hex_d3.Thm_WeilConjectures_CurveTrace_Nonreduced_relativeDimension_one_of_flat_quasiFinite_affineLine
import Theorems.hex_34.hex_6d.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_bijective_of_isIntegral
import Theorems.hex_77.hex_d6.Thm_WeilConjectures_Etale_chartLineAt_fibre_transfer
import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_isIso_of_graphModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem v1s_isIso_of_fibre {K : Type} [Field K] [IsAlgClosed K]
    {F G : SmallEtaleAbelianSheaf (Spec (.of K))} (f : F ⟶ G)
    (h : Function.Bijective ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map f)) : IsIso f := by
  have hP := isConservative_pointSmallEtale_ulift (ι := Unit) (fun _ ↦ 𝟙 (Spec (.of K))) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨(), x, rfl⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun _ : Unit ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map f) := by
    rintro ⟨_, ⟨⟨⟩⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (𝟙 (Spec (.of K))))).sheafFiber.map f)
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact h
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

private theorem v1s_fibreClass_bijective {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    (q : Z ⟶ Spec (.of K)) (r : ℕ) (F : SmallEtaleAbelianSheaf Z) :
    Function.Bijective (higherFibreClass q (𝟙 (Spec (.of K))) r F) := by
  have h0 := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_germ_topEtale_id ((higherDirectImage q r).obj F).obj)
  have h1 := bijective_higherGlobalSection_sepClosed q r F
  exact h0.comp (h1.comp (WeilConjectures.P1Proper.ElemFib.extTopEquiv F r).symm.bijective)

private theorem v1s_HFiniteEquiv_symm_natural {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G) (n : ℕ) (z : F.H n) :
    Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z) =
      (HFiniteEquiv p G n).symm (Sheaf.H.map ψ n z) := by
  apply (HFiniteEquiv p G n).injective
  rw [AddEquiv.apply_symm_apply]
  change HFinite p G n (Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z)) = _
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, ← Abelian.Ext.mapExactFunctor_mk₀, FinPush.HFinite_comp]
  have hz : HFinite p F n ((HFiniteEquiv p F n).symm z) = z := (HFiniteEquiv p F n).apply_symm_apply z
  rw [hz]

private theorem v1s_natural {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G)
    {W : SmallEtaleAbelianSheaf U} (κ : W ⟶ (smallEtalePullback (j ≫ p)).obj F) (z : (compactH j 2).obj W) :
    Sheaf.H.map ψ 2 (compactTransfer j p F ((compactH j 2).map κ z)) =
      compactTransfer j p G ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ψ) z) := by
  have hT : ∀ (H : SmallEtaleAbelianSheaf P) (lam : W ⟶ (smallEtalePullback (j ≫ p)).obj H),
      compactTransfer j p H ((compactH j 2).map lam z) =
        Sheaf.H.map ((smallEtalePushforward p).map ((shriek j).map lam) ≫ (supportedTrace j p).app H) 2
          ((HFiniteEquiv p ((shriek j).obj W) 2).symm z) := by
    intro H lam
    rw [Sheaf.H.map_comp_apply]
    exact (congrArg (Sheaf.H.map ((supportedTrace j p).app H) 2)
      (v1s_HFiniteEquiv_symm_natural p ((shriek j).map lam) 2 z)).symm
  rw [hT, hT, ← Sheaf.H.map_comp_apply]
  refine congrArg (fun φ ↦ Sheaf.H.map φ 2 ((HFiniteEquiv p ((shriek j).obj W) 2).symm z)) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((supportedTrace j p).naturality ψ).symm

private theorem v1s_chart {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (hXdense : DenseRange j)
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (q : Q ⟶ Spec (.of k)) (hq : p ≫ pY = q)
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    [IsSeparated (j ≫ q)] (hCurve : (j ≫ q).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (DX : Construction j q n hn) (DY : Construction jY pY n hn)
    {LX : SmallEtaleAbelianSheaf X} {LY : SmallEtaleAbelianSheaf Y} (θ : LY ⟶ mu Y n)
    (κ : LX ⟶ (smallEtalePullback (j ≫ p)).obj ((shriek jY).obj LY)) (z : (compactH j 2).obj LX) :
    trace DY (compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ((shriek jY).map θ)) z)) =
      trace DX ((compactH j 2).map
        (κ ≫ (smallEtalePullback (j ≫ p)).map ((shriek jY).map θ) ≫ transferCoeff u jY j p h n) z) := by
  subst hq
  rw [curveTrace_transfer u jY pY hYdense j p hXdense h hCurve n hn DX DY, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, Category.assoc]

private theorem v1s_phi {k : Type} [Field k] {X Y : Scheme.{0}} (f : Y ⟶ X) (c : X ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (smallEtalePullbackConstantIso f).inv.app (ZN n) ≫ (smallEtalePullback f).map (phi c n hζ) ≫
      muRestriction f n = phi (f ≫ c) n hζ := by
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hh : f ≫ c = (f ≫ c) ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id]
  have hφ := flat_naturality f (phi c n hζ) (phi (f ≫ c) n hζ)
    (betaConst f (ZN n)) (betaMu f n) (phi_betaMu f c (f ≫ c) (RingHom.id k) hh n hζ hζ)
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    ((adjG f).homEquiv _ _).symm_apply_apply _] at hφ
  have hφ' : (smallEtalePullback f).map (phi c n hζ) ≫ muRestriction f n =
      (constIso f (ZN n)).hom ≫ phi (f ≫ c) n hζ := hφ
  rw [hφ']
  exact (smallEtalePullbackConstantIso f).inv_hom_id_app_assoc _ _

private theorem v1s_bij_of_comp {α β γ : Type*} {f : α → β} {g : β → γ} {h : α → γ}
    (hg : Function.Injective g) (hh : Function.Bijective h) (e : ∀ z, g (f z) = h z) :
    Function.Bijective f := by
  refine ⟨fun z₁ z₂ hz ↦ hh.1 (by rw [← e, ← e, hz]), fun w ↦ ?_⟩
  obtain ⟨z, hz⟩ := hh.2 (g w)
  exact ⟨z, hg (by rw [e, hz])⟩

private theorem v1s_bij_of_comp_right {α β γ : Type*} {f : β → γ} {s : α → β} {h : α → γ}
    (hs : Function.Surjective s) (hh : Function.Bijective h) (e : ∀ z, f (s z) = h z) :
    Function.Bijective f := by
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨z₁, rfl⟩ := hs b₁
    obtain ⟨z₂, rfl⟩ := hs b₂
    rw [hh.1 ((e z₁).symm.trans (hb.trans (e z₂)))]
  · obtain ⟨z, hz⟩ := hh.2 w
    exact ⟨s z, by rw [e, hz]⟩

private theorem v1s_transfer_bij {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (hXdense : DenseRange j) (q : Q ⟶ Spec (.of k))
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    [IsSeparated (j ≫ q)] (hCurve : (j ≫ q).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (DX : Construction j q n hn) (DY : Construction jY pY n hn)
    (hDY : Function.Injective (trace DY)) (hDX : Function.Bijective (trace DX))
    {LX : SmallEtaleAbelianSheaf X} {LY : SmallEtaleAbelianSheaf Y} (θ : LY ⟶ mu Y n) (hθ : IsIso θ)
    (ρ : LX ⟶ mu X n) (hρ : IsIso ρ)
    (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (pu : Q ⟶ P) [IsFinite pu] (hΓu : j ≫ pu = u ≫ jY) (hpu : pu ≫ pY = q)
    [Flat (j ≫ pu)] [LocallyOfFinitePresentation (j ≫ pu)]
    (κu : LX ⟶ (smallEtalePullback (j ≫ pu)).obj ((shriek jY).obj LY))
    (hu : κu ≫ (smallEtalePullback (j ≫ pu)).map ((shriek jY).map θ) ≫ transferCoeff u jY j pu hΓu n = ρ) :
    Function.Bijective (fun z : (compactH j 2).obj LX ↦
      compactTransfer j pu ((shriek jY).obj LY) ((compactH j 2).map κu z)) := by
  have : IsIso ((shriek jY).map θ) := Functor.map_isIso _ _
  have hH : Function.Injective (Sheaf.H.map ((shriek jY).map θ) 2) := by
    refine Function.LeftInverse.injective (g := Sheaf.H.map (inv ((shriek jY).map θ)) 2) fun w ↦ ?_
    rw [← Sheaf.H.map_comp_apply, IsIso.hom_inv_id, Sheaf.H.map_id_apply]
  have hρb : Function.Bijective ((compactH j 2).map ρ) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (Functor.map_isIso _ _)
  refine v1s_bij_of_comp (g := fun w ↦ trace DY (Sheaf.H.map ((shriek jY).map θ) 2 w))
    (hDY.comp hH) (hDX.comp hρb) fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [v1s_natural j pu ((shriek jY).map θ) κu z,
    v1s_chart u jY pY hYdense j pu hXdense hΓu q hpu hCurve n hn DX DY θ κu z, hu]

/-- For an integral curve with a graph model, the line chart trace is an isomorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral X]
    (u : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    {x : X ⟶ Spec (.of K)} (hx : u ≫ (P1.ιU K ≫ P1.π K) = x)
    (c : Model x) (hc : LocallyProjective K c.p) (hd : DenseRange c.j)
    (pu : c.P ⟶ P1 K) [IsFinite pu] (hΓu : c.j ≫ pu = u ≫ P1.ιU K) (hpu : pu ≫ P1.π K = c.p) (ν : ℕ) :
    IsIso ((chartLineAt ℓ hℓ K u a ha hx c hc).app ν) := by
  have : Flat (c.j ≫ pu) := by rw [hΓu]; infer_instance
  have : LocallyOfFinitePresentation (c.j ≫ pu) := by rw [hΓu]; infer_instance
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hℓ0⟩
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have : NeZero ((ℓ ^ (ν + 1) : ℕ) : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (ℓ ^ (ν + 1))
  have : SmoothOfRelativeDimension 1 (P1.ιU K ≫ P1.π K) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU K ≫ P1.π K))
  have hdY : DenseRange (P1.ιU K) :=
    (P1.ιU K).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hxu : c.j ≫ c.p = u ≫ P1.ιU K ≫ P1.π K := by rw [← hpu, reassoc_of% hΓu]
  have : Flat (c.j ≫ c.p) := by rw [hxu]; infer_instance
  have : LocallyOfFinitePresentation (c.j ≫ c.p) := by rw [hxu]; infer_instance
  have : QuasiCompact (c.j ≫ c.p) := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have : IsSeparated (c.j ≫ c.p) := inferInstance
  have hCurve : (c.j ≫ c.p).HasRelativeDimension 1 := by
    rw [hxu]; exact relativeDimension_one_of_flat_quasiFinite_affineLine u (P1.ιU K ≫ P1.π K)
  have : QuasiCompact (P1.ιU K ≫ P1.π K) :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have hCurveY : (P1.ιU K ≫ P1.π K).HasRelativeDimension 1 := by
    simpa only [Category.id_comp] using
      relativeDimension_one_of_flat_quasiFinite_affineLine (𝟙 (Spec (.of (Polynomial K)))) (P1.ιU K ≫ P1.π K)
  obtain ⟨DX⟩ := nonreduced_curve_trace_construction (c.j ≫ c.p) hCurve c.j c.p rfl hd (ℓ ^ (ν + 1)) hn
  obtain ⟨DY⟩ := nonreduced_curve_trace_construction (P1.ιU K ≫ P1.π K) hCurveY (P1.ιU K) (P1.π K) rfl hdY
    (ℓ ^ (ν + 1)) hn
  have hDY := trace_bijective_of_isIntegral DY
  have hDX := trace_bijective_of_isIntegral DX

  let θ := phi (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ
  let ρ := phi (c.j ≫ c.p) (ℓ ^ (ν + 1)) hζ
  let κ := chartCoeff u (P1.ιU K) c.j pu hΓu ((CurveTr.Lseq ℓ).obj ν)
  have hu : κ ≫ (smallEtalePullback (c.j ≫ pu)).map ((shriek (P1.ιU K)).map θ) ≫
      transferCoeff u (P1.ιU K) c.j pu hΓu (ℓ ^ (ν + 1)) = ρ :=
    (chartCoeff_shriek_transferCoeff u (P1.ιU K) c.j pu hΓu ((CurveTr.Lseq ℓ).obj ν) (ℓ ^ (ν + 1)) θ).trans
      ((v1s_phi u (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ).trans
        (congrArg (fun s ↦ phi s (ℓ ^ (ν + 1)) hζ) hxu.symm))

  have hT := v1s_transfer_bij (P1.ιU K) (P1.π K) hdY c.j hd c.p hCurve (ℓ ^ (ν + 1)) hn DX DY hDY.1 hDX
    (LX := (CurveTr.Dsh ℓ X).obj ν) (LY := (CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν)
    θ (phi_isIso _ _ _) ρ (phi_isIso _ _ _) u pu hΓu hpu κ hu

  have hA : Function.Bijective ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
      ((affineLineTop ℓ hℓ K).hom.app ν)) := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hR := hA.comp ((v1s_fibreClass_bijective (P1.π K) 2 _).comp hT)
  apply v1s_isIso_of_fibre
  refine v1s_bij_of_comp_right (higherFibreClass_surjective c.p 2 _) hR fun z ↦ ?_
  exact chartLineAt_fibre_transfer ℓ hℓ u hx a ha c hc pu hΓu hpu ν z

end WeilConjectures.Etale
end

end
