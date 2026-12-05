-- Prove2me | solution 1 for WeilConjectures.Etale.chartTrace_stalk_baseChange_of_fibreModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:21:09.931112+00:00
-- url     : https://prove2.me/submissions/f953b936-cb6e-4861-a10b-f41a94fe254d

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Theorems.hex_1f.hex_0a.Thm_WeilConjectures_Etale_RSts_chartTrace_stalk_baseChange_core
import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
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
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Theorems.hex_e7.hex_ee.Thm_WeilConjectures_Etale_RSts_fibreRestriction_tsZ_eq_stalkBaseChange_germ

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartTrace_stalk_baseChange_of_fibreModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

end WeilConjectures.Etale.RSts

open WeilConjectures.Etale.RSts in
set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The chart trace commutes with étale base change on stalks -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : A →+* B)
    (hφ : φ.comp (algebraMap K A) = algebraMap K B) [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ))]
    {X M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    (hc : LocallyProjective K (pΓ ≫ P1.π A))
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    {X' M' P' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X']
    (i' : X' ⟶ M') [IsOpenImmersion i'] (t' : M' ⟶ P') [IsOpenImmersion t']
    (r' : M' ⟶ 𝔸¹[B]) [IsFinite r'] (pΓ' : P' ⟶ P1 B) [IsFinite pΓ']
    [Flat (i' ≫ r')] [LocallyOfFinitePresentation (i' ≫ r')]
    (hc' : LocallyProjective K (pΓ' ≫ P1.π B))
    (fac' : (i' ≫ t') ≫ (pΓ' ≫ P1.π B) = (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
    {vX : X' ⟶ X} {vM : M' ⟶ M} {vP : P' ⟶ P} {g' : P1 B ⟶ P1 A}
    (hJc : IsPullback vX i' i vM)
    (hPc : IsPullback vM r' r (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))))
    (hJ : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (P1.ιU B) (P1.ιU A) g')
    (hP : IsPullback g' (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX (i' ≫ t') (i ≫ t) vP)
    (hPf : IsPullback vP (pΓ' ≫ P1.π B) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : φ ζ ^ (ℓ ^ (ν + 1)) = 1) (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (φ ζ ^ k - 1))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ' : B →+* Ω)
    (x : ToType ((relHPre (pΓ ≫ P1.π A) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).obj
      (Opposite.op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))))) :
    ∃ z' : (compactH ({ P := P', j := i' ≫ t', p := pΓ' ≫ P1.π B, fac := fac' } :Model ((i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))).j 2).obj ((CurveTr.Dsh ℓ X').obj ν),
      (∀ c : ToType (ZN.{0} (ℓ ^ (ν + 1))),
        (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))).sheafFiber.map
            (affineLineChartTrace ℓ K hℓ B (i' ≫ r') (openFiniteModel i' r')
              ({ P := P', j := i' ≫ t', p := pΓ' ≫ P1.π B, fac := fac' } :
                Model ((i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))) hc' ν hζ' hu')
            (higherFibreClass ({ P := P', j := i' ≫ t', p := pΓ' ≫ P1.π B, fac := fac' } :Model ((i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))).p (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) 2 ((shriek ({ P := P', j := i' ≫ t', p := pΓ' ≫ P1.π B, fac := fac' } :Model ((i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))).j).obj ((CurveTr.Dsh ℓ X').obj ν)) z') =
          constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) (ZN.{0} (ℓ ^ (ν + 1))) c →
        (Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).sheafFiber.map
            (affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r)
              ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :
                Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc ν hζ hu)
            ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
                Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
              (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
              (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
              ((higherDirectImage ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))).p 2).obj
                (((shriek ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))).j).obj ((CurveTr.Dsh ℓ X).obj ν)))).obj
              ((toHigherDirectImage ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))).p 2
                (((shriek ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))).j).obj ((CurveTr.Dsh ℓ X).obj ν)))).app _ x)) =
          constGerm ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))
            (ZN.{0} (ℓ ^ (ν + 1))) c) ∧
      (∀ {iF : pullback (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ)) ⟶ P'}
          {uF : pullback (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
            Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ⟶ X'}
          (hJ' : IsPullback uF (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
            Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) (i' ≫ t') iF)
          (_ : iF ≫ vP = pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
            Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))
          (_ : iF ≫ pΓ' ≫ P1.π B = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
            Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) ≫
            (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))),
        cohomologyToStalk (pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
            Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) 2 _
          (Sheaf.H.map (targetFiberIso (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
              Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ((CurveTr.Lseq ℓ).obj ν)).inv 2
            (Sheaf.H.map ((shriekCartesianIso (i' ≫ t') iF uF _ hJ').hom.app (constZN X' (ℓ ^ (ν + 1))) ≫
                (shriek _).map (constIso uF (ZN.{0} (ℓ ^ (ν + 1)))).hom) 2
              (pullbackCoeff iF ((smallEtalePullbackPushforwardAdjunction iF).unit.app
                ((shriek (i' ≫ t')).obj (constZN X' (ℓ ^ (ν + 1))))) 2 z'))) =
          stalkBaseChange (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
              Spec.map (CommRingCat.ofHom φ)) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))
            ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
                Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
              (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
              (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
              ((higherDirectImage (pΓ ≫ P1.π A) 2).obj
                (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).obj
              ((toHigherDirectImage (pΓ ≫ P1.π A) 2
                (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).app _ x))) := by

  have hqB : QuasiCompact (pΓ' ≫ P1.π B) := inferInstance
  have hsB : QuasiSeparated (pΓ' ≫ P1.π B) := inferInstance
  refine ⟨tsZ ℓ (Spec.map (CommRingCat.ofHom φ)) hJf hPf ν x, fun c0 hc0 ↦ ?_, ?_⟩
  · exact WeilConjectures.Etale.RSts.chartTrace_stalk_baseChange_core ℓ hℓ φ (i ≫ r) (openFiniteModel i r)
      ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } :
        Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc
      (i' ≫ r') (openFiniteModel i' r')
      ({ P := P', j := i' ≫ t', p := pΓ' ≫ P1.π B, fac := fac' } :
        Model ((i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))) hc'
      hJc hPc hJ hP hJf hPf hqB hsB ν hζ hu hζ' hu' ρ' x c0 hc0
  · exact WeilConjectures.Etale.RSts.fibreRestriction_tsZ_eq_stalkBaseChange_germ ℓ (i ≫ t) (i' ≫ t') (Spec.map (CommRingCat.ofHom φ)) hJf hPf hqB hsB ν
      (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) x
end

end
