-- Prove2me | solution 1 for GlobalTheory.CM.LieGlue.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:26.048841+00:00
-- url     : https://prove2.me/submissions/175153eb-c836-4da6-b1d7-57a04d60a1a4

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_c0.hex_fe.Thm_GlobalTheory_CM_LieGlue_isPullback_dualMap
import Theorems.hex_24.hex_33.Thm_GlobalTheory_CM_EllComp_dualMapR_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_48.hex_f7.Thm_GlobalTheory_DedekindExt_exists_of_locally
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.CM.LieGlue
theorem _root_.solution (f : R →+* R') (hf : Function.Injective f) {A : Over (Sp R)} [IsSeparated A.hom] {I : Type}
    (r : I → R) (hr : Ideal.span (Set.range r) = ⊤) (g : ∀ i, Localization.Away (r i) →+* R')
    (hg : ∀ i, (g i).comp (algebraMap R _) = f) (w : Sp (DualNumber R') ⟶ A.left)
    (t : ∀ i, Sp (DualNumber (Localization.Away (r i))) ⟶ A.left)
    (ht : ∀ i, t i ≫ A.hom = (epsR _).hom ≫ spMap (algebraMap R (Localization.Away (r i))))
    (hw : ∀ i, spMap (Chart.dualMapR (g i)) ≫ t i = w) :
    ∃ u : epsR R ⟶ A, spMap (Chart.dualMapR f) ≫ u.left = w := by
  have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom f) hf
  have : Flat (epsR R).hom := by
    have : Module.Free R (DualNumber R) := inferInstanceAs (Module.Free R (R × R))
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))))
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  obtain ⟨u, hu, e⟩ := DedekindExt.exists_of_locally (f := w) (epsR R).hom A.hom (isPullback_dualMap f) fun x => by
    have : ∃ i, r i ∉ ((epsR R).hom x : PrimeSpectrum R).asIdeal := by
      by_contra! hc
      exact ((epsR R).hom x : PrimeSpectrum R).isPrime.ne_top
        (top_le_iff.1 (hr ▸ Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hc i)))
    obtain ⟨i, hi⟩ := this
    have hp := isPullback_dualMap (algebraMap R (Localization.Away (r i)))
    have ho : IsOpenImmersion (spMap (algebraMap R (Localization.Away (r i)))) := inferInstance
    have hopen : IsOpenImmersion (spMap (Chart.dualMapR (algebraMap R (Localization.Away (r i))))) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip ho
    refine ⟨_, _, hopen, t i, ?_, (ht i).trans hp.w.symm, fun T a a' h => ?_⟩
    · have : ((epsR R).hom x : PrimeSpectrum R) ∈
          Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r i)))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (r i)) (r i)]
        exact hi
      obtain ⟨y, hy⟩ := this
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hp x y hy.symm
      exact ⟨z, hz⟩
    · rw [← hg i, ← EllComp.dualMapR_comp (algebraMap R _) (g i), ← Category.assoc, cancel_mono] at h
      rw [h, Category.assoc, hw]
  exact ⟨Over.homMk u hu, e⟩
end GlobalTheory.CM.LieGlue
