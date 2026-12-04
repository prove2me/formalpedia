-- Prove2me | solution 1 for P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:47:58.42223+00:00
-- url     : https://prove2.me/submissions/3868edde-a67f-4b6b-be2c-94e3ab018df7

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Theorems.hex_1d.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_mem_complEmbPreimage_of_complOrderEmb_eq
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_a3.hex_f9.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_top_eq_map_appTop
import Theorems.hex_ba.hex_19.Thm_AlgebraicGeometry_Scheme_IdealSheafData_ofIdealTop_ideal_top
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_3e.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordIdeal_eq_comap_coordSubspaceIdeal
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_1b.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictToSubscheme_coord
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_bc.hex_52.Thm_FunctorialResolution_EmbeddedResolution_coordSubspaceIdeal_eq_ofIdealTop_span_coord
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
private theorem coordIdeal_ideal_top_eq_map {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : EtaleChart p' V n) (T : Finset (Fin n)) :
    (d.coordIdeal T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.coord '' (T : Set (Fin n)))) := by
  rw [EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop,
    coordSubspaceIdeal_eq_ofIdealTop_span_coord, Scheme.IdealSheafData.ofIdealTop_ideal_top, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm
private theorem comap_opensι_ideal_top_eq_map {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← opensι_appLE_top_eq_topIso_inv V]
  exact Scheme.IdealSheafData.comap_ideal_eq_map_appLE J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (hZ : restrictIdeal Z U = c.coordIdeal S)
    (hH : restrictIdeal H U = c.coordIdeal {a}) :
    restrictIdeal (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.restrictToSubscheme hU H {a} hH).coordIdeal (complEmbPreimage m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpen_preimage_subschemeι H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.coord a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.ideal_eq_span_coord hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have hval := congrArg (fun f => (CommRingCat.Hom.hom f) (c.coord a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hval
    rw [Scheme.Hom.appLE_eq_app, hval,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hspan : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coord '' (S : Set (Fin m))))
      = Ideal.span ((c.restrictToSubscheme hU H {a} hH).coord ''
          ((complEmbPreimage m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases hja : j = a
      · subst hja
        rw [hφa]
        exact Ideal.zero_mem _
      · have hjnot : j ∉ ({a} : Finset (Fin m)) := by simpa using hja
        obtain ⟨i, hi⟩ := exists_complOrderEmb_eq m ({a} : Finset (Fin m)) hjnot
        have hiT : i ∈ complEmbPreimage m S a :=
          mem_complEmbPreimage_of_complOrderEmb_eq m S a (Finset.mem_coe.mp hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr hiT, ?_⟩
        rw [c.restrictToSubscheme_coord hU H {a} hH i, hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.restrictToSubscheme_coord hU H {a} hH i]
      exact Ideal.subset_span ⟨c.coord (complOrderEmb m {a} i),
        ⟨complOrderEmb m {a} i, Finset.mem_coe.mpr ((mem_complEmbPreimage m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have hideal : (restrictIdeal (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.restrictToSubscheme hU H {a} hH).coordIdeal (complEmbPreimage m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [restrictIdeal_eq_comap_ι, comap_opensι_ideal_top_eq_map (Z.comap H.subschemeι) hW,
      coordIdeal_ideal_top_eq_map,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.ideal_eq_span_coord hU Z S hZ, Ideal.map_span, hspan]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective hideal
end FunctorialResolution.EmbeddedResolution
