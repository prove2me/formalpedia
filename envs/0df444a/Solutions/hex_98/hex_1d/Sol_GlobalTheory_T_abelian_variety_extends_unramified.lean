-- Prove2me | solution 1 for GlobalTheory.T.abelian_variety_extends_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:10:22.299483+00:00
-- url     : https://prove2.me/submissions/cb39fdc8-7f39-44ec-ac85-c33acd66de2f

import Mathlib
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExtendsUnramified
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_96.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExtendsUnramifiedStatement
import Theorems.hex_cf.hex_bf.Thm_GlobalTheory_UnramifiedClosure_flat_spec
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_UnramifiedClosure_isPullback_spec
import Theorems.hex_bb.hex_32.Thm_GlobalTheory_UnramifiedClosure_schDom_spMap
import Theorems.hex_64.hex_5d.Thm_GlobalTheory_isSchemeTheoreticallyDominant_toImage
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UnramifiedClosure
theorem GlobalTheory.UnramifiedClosure.closure_baseChange : ∀ (R K W K' : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K'] [Algebra W K'] [IsFractionRing W K'] [Algebra R W] [Algebra K K'] [Algebra R K'] [IsScalarTower R W K'] [IsScalarTower R K K'], (maximalIdeal R).map (algebraMap R W) = maximalIdeal W → ∀ (P : Over (Sp R)), QuasiSeparated P.hom → ∀ (A : Over (Sp K)), QuasiCompact A.hom → ∀ (G : Over (Sp W)), QuasiCompact G.hom → Flat G.hom → ∀ (e : (Over.pullback (spMap (algebraMap W K'))).obj G ≅ (Over.pullback (spMap (algebraMap K K'))).obj A) (iA : A.left ⟶ P.left) (hA : iA ≫ P.hom = A.hom ≫ spMap (algebraMap R K)), IsClosedImmersion (pullback.lift iA A.hom hA) → ∀ (iG : G.left ⟶ P.left) (hG : iG ≫ P.hom = G.hom ≫ spMap (algebraMap R W)), IsClosedImmersion (pullback.lift iG G.hom hG) → e.hom.left ≫ pullback.fst A.hom (spMap (algebraMap K K')) ≫ iA = pullback.fst G.hom (spMap (algebraMap W K')) ≫ iG → ∃ (X : Over (Sp R)) (a : A.left ⟶ X.left) (g : G.left ⟶ X.left), IsPullback a A.hom X.hom (spMap (algebraMap R K)) ∧ IsPullback g G.hom X.hom (spMap (algebraMap R W)) ∧ e.hom.left ≫ pullback.fst A.hom (spMap (algebraMap K K')) ≫ a = pullback.fst G.hom (spMap (algebraMap W K')) ≫ g := by
  intro R K W K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm P hP A hAq G hGq hGf e iA hA hcA iG hG hcG hcomp

  have hjp : IsPreimmersion (spMap (algebraMap R K)) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have hjf : Flat (spMap (algebraMap R K)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))
  have hjW : Flat (spMap (algebraMap R W)) := flat_spec R W hm
  have hsq := isPullback_spec R K W K' hm
  have hqc : QuasiCompact iA := by
    have : QuasiCompact (iA ≫ P.hom) := by rw [hA]; infer_instance
    exact QuasiCompact.of_comp iA P.hom
  have hdom : IsSchemeTheoreticallyDominant iA.toImage := GlobalTheory.isSchemeTheoreticallyDominant_toImage iA
  let X : Over (Sp R) := Over.mk (iA.imageι ≫ P.hom)
  have hXh : X.hom = iA.imageι ≫ P.hom := rfl
  have hXa : iA.toImage ≫ X.hom = A.hom ≫ spMap (algebraMap R K) := by
    rw [hXh, Scheme.Hom.toImage_imageι_assoc, hA]
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion.{0} :=
    ⟨fun f g hf hg ↦ @IsClosedImmersion.comp _ _ _ f g hf hg⟩

  let t : A.left ⟶ pullback X.hom (spMap (algebraMap R K)) := pullback.lift iA.toImage A.hom hXa
  let mK : pullback X.hom (spMap (algebraMap R K)) ⟶ pullback P.hom (spMap (algebraMap R K)) :=
    pullback.map _ _ _ _ iA.imageι (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have hmK : IsClosedImmersion mK :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion.{0}) inferInstance inferInstance rfl (by simp)
  have htm : t ≫ mK = pullback.lift iA A.hom hA := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        Scheme.Hom.toImage_imageι]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id]
  have : IsClosedImmersion (t ≫ mK) := htm ▸ hcA
  have ht : IsClosedImmersion t := IsClosedImmersion.of_comp_isClosedImmersion t mK
  have hpb : IsPullback (𝟙 A.left) t iA.toImage (pullback.fst X.hom (spMap (algebraMap R K))) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, pullback.lift_fst]⟩
  have htd : IsSchemeTheoreticallyDominant t := .of_isPullback hpb
  have : IsIso t := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr t.ker_eq_bot
  have hIa : IsPullback iA.toImage A.hom X.hom (spMap (algebraMap R K)) :=
    IsPullback.of_iso_pullback ⟨hXa⟩ (asIso t) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

  have hAK : IsPullback (pullback.fst A.hom (spMap (algebraMap K K')))
      (pullback.snd A.hom (spMap (algebraMap K K')) ≫ spMap (algebraMap W K'))
      (A.hom ≫ spMap (algebraMap R K)) (spMap (algebraMap R W)) :=
    (IsPullback.of_hasPullback A.hom (spMap (algebraMap K K'))).paste_vert hsq
  let mW : pullback X.hom (spMap (algebraMap R W)) ⟶ pullback P.hom (spMap (algebraMap R W)) :=
    pullback.map _ _ _ _ iA.imageι (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have hmW : IsClosedImmersion mW :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion.{0}) inferInstance inferInstance rfl (by simp)
  let n : pullback (A.hom ≫ spMap (algebraMap R K)) (spMap (algebraMap R W)) ⟶
      pullback X.hom (spMap (algebraMap R W)) :=
    pullback.map _ _ _ _ iA.toImage (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hXa]) (by simp)
  have hL : IsPullback (pullback.fst (A.hom ≫ spMap (algebraMap R K)) (spMap (algebraMap R W))) n
      iA.toImage (pullback.fst X.hom (spMap (algebraMap R W))) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback X.hom (spMap (algebraMap R W)))
    have h1 : n ≫ pullback.snd X.hom (spMap (algebraMap R W)) =
        pullback.snd (A.hom ≫ spMap (algebraMap R K)) (spMap (algebraMap R W)) := by
      rw [pullback.lift_snd, Category.comp_id]
    rw [h1, hXa]
    exact IsPullback.of_hasPullback _ _
  have hn : IsSchemeTheoreticallyDominant n := .of_isPullback hL
  have hsd : IsSchemeTheoreticallyDominant (spMap (algebraMap W K')) :=
    schDom_spMap _ (IsFractionRing.injective W K')
  have hu : IsSchemeTheoreticallyDominant (pullback.fst G.hom (spMap (algebraMap W K'))) :=
    inferInstance
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let v : pullback G.hom (spMap (algebraMap W K')) ⟶ pullback X.hom (spMap (algebraMap R W)) :=
    e.hom.left ≫ hAK.isoPullback.hom ≫ n
  have hv : IsSchemeTheoreticallyDominant v := inferInstance
  let cG : G.left ⟶ pullback P.hom (spMap (algebraMap R W)) := pullback.lift iG G.hom hG
  have hes : e.hom.left ≫ pullback.snd A.hom (spMap (algebraMap K K')) =
      pullback.snd G.hom (spMap (algebraMap W K')) := Over.w e.hom
  have hcomm : pullback.fst G.hom (spMap (algebraMap W K')) ≫ cG = v ≫ mW := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← hcomp]
      simp only [v, mW, n, Category.assoc]
      rw [pullback.lift_fst]
      try simp only [Category.assoc]
      rw [pullback.lift_fst_assoc]
      try simp only [Category.assoc]
      rw [IsPullback.isoPullback_hom_fst_assoc, Scheme.Hom.toImage_imageι]
    · rw [Category.assoc, pullback.lift_snd]
      simp only [v, mW, n, Category.assoc]
      rw [pullback.lift_snd, Category.comp_id (pullback.snd X.hom (spMap (algebraMap R W))),
        pullback.lift_snd,
        Category.comp_id (pullback.snd (A.hom ≫ spMap (algebraMap R K)) (spMap (algebraMap R W))),
        IsPullback.isoPullback_hom_snd, reassoc_of% hes]
      exact pullback.condition
  have hker : mW.ker = cG.ker := by
    have h1 : (pullback.fst G.hom (spMap (algebraMap W K')) ≫ cG).ker = cG.ker := by
      rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    have h2 : (v ≫ mW).ker = mW.ker := by
      rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← h1, ← h2, hcomm]
  let ψ : G.left ⟶ pullback X.hom (spMap (algebraMap R W)) := IsClosedImmersion.lift mW cG hker.le
  have hψ : ψ ≫ mW = cG := IsClosedImmersion.lift_fac _ _ _
  have : IsIso ψ := IsClosedImmersion.isIso_lift mW cG hker
  have hψs : ψ ≫ pullback.snd X.hom (spMap (algebraMap R W)) = G.hom := by
    have h := congrArg (· ≫ pullback.snd P.hom (spMap (algebraMap R W))) hψ
    simp only [Category.assoc] at h
    rwa [pullback.lift_snd, Category.comp_id, pullback.lift_snd] at h
  have hIg : IsPullback (ψ ≫ pullback.fst X.hom (spMap (algebraMap R W))) G.hom X.hom
      (spMap (algebraMap R W)) :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hψs]⟩
      (asIso ψ) rfl hψs
  refine ⟨X, iA.toImage, ψ ≫ pullback.fst X.hom (spMap (algebraMap R W)), hIa, hIg, ?_⟩
  rw [← cancel_mono iA.imageι]
  have h3 : pullback.fst X.hom (spMap (algebraMap R W)) ≫ iA.imageι =
      mW ≫ pullback.fst P.hom (spMap (algebraMap R W)) := (pullback.lift_fst _ _ _).symm
  simp only [Category.assoc]
  rw [Scheme.Hom.toImage_imageι, h3, reassoc_of% hψ, pullback.lift_fst, hcomp]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : ∀ (R K W K' : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K'] [Algebra W K'] [IsFractionRing W K'] [Algebra R W] [Algebra K K'] [Algebra R K'] [IsScalarTower R W K'] [IsScalarTower R K K'], (maximalIdeal R).map (algebraMap R W) = maximalIdeal W → ∀ (P : Over (Sp R)), QuasiSeparated P.hom → ∀ (A : Over (Sp K)), QuasiCompact A.hom → ∀ (G : Over (Sp W)), QuasiCompact G.hom → Flat G.hom → ∀ (e : (Over.pullback (spMap (algebraMap W K'))).obj G ≅ (Over.pullback (spMap (algebraMap K K'))).obj A) (iA : A.left ⟶ P.left) (hA : iA ≫ P.hom = A.hom ≫ spMap (algebraMap R K)), IsClosedImmersion (pullback.lift iA A.hom hA) → ∀ (iG : G.left ⟶ P.left) (hG : iG ≫ P.hom = G.hom ≫ spMap (algebraMap R W)), IsClosedImmersion (pullback.lift iG G.hom hG) → e.hom.left ≫ pullback.fst A.hom (spMap (algebraMap K K')) ≫ iA = pullback.fst G.hom (spMap (algebraMap W K')) ≫ iG → ∃ (X : Over (Sp R)) (a : A.left ⟶ X.left) (g : G.left ⟶ X.left), IsPullback a A.hom X.hom (spMap (algebraMap R K)) ∧ IsPullback g G.hom X.hom (spMap (algebraMap R W)) ∧ e.hom.left ≫ pullback.fst A.hom (spMap (algebraMap K K')) ≫ a = pullback.fst G.hom (spMap (algebraMap W K')) ≫ g := by
  first | exact @GlobalTheory.UnramifiedClosure.closure_baseChange | exact GlobalTheory.UnramifiedClosure.closure_baseChange | (intros; apply GlobalTheory.UnramifiedClosure.closure_baseChange <;> assumption)
