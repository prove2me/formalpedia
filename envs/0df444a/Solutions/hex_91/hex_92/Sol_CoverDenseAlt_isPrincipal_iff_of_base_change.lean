-- Prove2me | solution 1 for CoverDenseAlt.isPrincipal_iff_of_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:53.380832+00:00
-- url     : https://prove2.me/submissions/ec914a12-3615-4074-b726-97748bebe3ba

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_a2.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsSecOfFlatPull
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Theorems.hex_60.hex_95.Thm_CoverDenseAlt_isAmpleLB_desc
import Theorems.hex_43.hex_82.Thm_CoverDenseAlt_kTriv_desc
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_amplePt
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L L' : Type) [Field L] [Field L'] (e : L →+* L') (t : SAB H (Sp L)) (t' : SAB H (Sp L')) (_ : SABMap t' t (spMap e)), IsPrincipal t' ↔ IsPrincipal t := by
  intro E _ _ _ H L L' _ _ e t t' m
  obtain ⟨w, hw, -⟩ := m.lin
  have hfl : Flat (spMap e) := inferInstance
  have hsu : Surjective (spMap e) := inferInstance
  constructor
  · rintro ⟨hp, ha, hk⟩
    have := t.semi.smooth
    have := t.semi.separated
    have : UniversallyClosed t.G.hom := MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) m.cart.1.flip ⟨⟨hsu, hfl⟩, inferInstance⟩ inferInstance
    have hp₀ : IsProper t.G.hom := {}
    refine ⟨hp₀, ?_, kTriv_desc m.cart t.PP.isLB t'.PP.isLB ⟨w, hw⟩ hk⟩
    refine (GlobalTheory.relAmple_iff_isAmpleLB_of_isAffine t.G t.PP.isLB).2
      (isAmpleLB_desc e t.G.hom t'.G.hom m.φ m.cart.1 _ t.PP.isLB ?_)
    exact (GlobalTheory.isAmpleLB_of_relAmple_of_isAffine t'.G t'.PP.isLB ha).of_lbIso (LB.isLB_pull t.PP.isLB _)
      (LBIso.symm ⟨w, hw⟩)
  · rintro ⟨hp, ha, hk⟩
    exact ⟨MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 hp,
      amplePt _ _ _ _ _ _ m.cart _ _ t.PP.isLB t'.PP.isLB ⟨w, hw⟩ ha hk⟩
end CoverDenseAlt
