-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.isBlowupAlongIdealSheaf_coprod_desc_centerOffDetached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:44.273273+00:00
-- url     : https://prove2.me/submissions/9f91f9d2-5a40-4e28-95a6-53c96b178e21

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_7d.hex_37.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProper
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_1a.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
import Definitions.hex_aa.hex_cd.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeCoproduct
import Definitions.hex_9f.hex_86.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ReducedSubscheme
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Theorems.hex_e5.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_noetherianSpace_strictTransform_of_noetherianSpace_schemeAt
import Theorems.hex_93.hex_a5.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_quasiCompact_strictTransform__blowdown_2a5b172d590c
import Theorems.hex_23.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_coe_detachedOpens
import Theorems.hex_cd.hex_41.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_disjoint_detachedOpens_detachedClosureCompl
import Theorems.hex_cd.hex_2f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_union_detachedOpens_detachedClosureCompl
import Theorems.hex_3a.hex_db.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosed_detachedClosureCompl
import Theorems.hex_0c.hex_d5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_image_detachedLocus_subset_ambientCenter_support
import Theorems.hex_9d.hex_05.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_support_centerOffDetached_subset_detachedClosureCompl
import Theorems.hex_0e.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isReduced_strictTransform_of_isNoetherian
import Theorems.hex_6b.hex_5c.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_iso_hom_comp
import Theorems.hex_8c.hex_a8.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_of_comap_of_isOpenImmersion_cover
import Theorems.hex_4b.hex_7c.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_of_isIso
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_b3.hex_f6.Thm_FunctorialResolution_Blowup_comap_eq_top_of_notMem_support
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_51.hex_72.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_centerOffDetached_eq
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_15.hex_54.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_centerOffDetached_eq
import Theorems.hex_cb.hex_78.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedClosureCompl_coe
import Theorems.hex_17.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedClosure_coe
import Theorems.hex_0f.hex_45.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ
import Theorems.hex_a8.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_zero
import Theorems.hex_48.hex_52.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedIdeal_eq
import Theorems.hex_cf.hex_93.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_center
import Theorems.hex_3d.hex_71.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_length
import Theorems.hex_48.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_tower
import Theorems.hex_07.hex_b8.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosed_detachedLocus
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_e8.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_exists_iso_subscheme_vanishingIdeal_of_isClosed
import Theorems.hex_7a.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_isBlowupAlongIdealSheaf_strictTransformLiftOfClosedImmersion
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_01.hex_66.Thm_FunctorialResolution_EmbeddedResolution_strictTransformLiftOfClosedImmersion_comp
import Theorems.hex_fd.hex_70.Thm_FunctorialResolution_EmbeddedResolution_support_strictTransform_eq_closure_preimage
import Theorems.hex_b6.hex_96.Thm_P2M_FunctorialResolution_Blowup_comap_ker_subscheme__comp_0b937eab6fcc
import Theorems.hex_35.hex_87.Thm_P2M_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformMap_comp_strictTransform__d73a75e45c4a
import Theorems.hex_da.hex_56.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformMap_comp_strictTransform__e57863292142
import Theorems.hex_61.hex_3e.Thm_P2M_FunctorialResolution_EmbeddedResolution_comap_ker_subscheme__comp_6d441ab4fd0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
variable (S : EmbeddedBlowupSequence k Y pY)
private theorem noetherianSpace_of_isClosedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have hcl := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact hcl.toIsEmbedding.toIsInducing.noetherianSpace
private theorem range_coprod_inl_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      simpa using h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra hzn
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [Blowup.range_coprod_inr_eq_compl]
      exact hzn
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      simpa using h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)
private theorem range_coprod_inr_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      simpa using h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [Blowup.range_coprod_inr_eq_compl]
    intro hzl
    obtain ⟨x, rfl⟩ := hzl
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      simpa using h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz
private theorem exists_iso_subscheme_of_eq_vanishingIdeal {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (hJ : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst hJ
  exact exists_iso_subscheme_vanishingIdeal_of_isClosed C hC
private theorem isBlowupAlongIdealSheaf_lift_of_comp_eq {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (Blowup.strictTransform π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (Blowup.strictTransform π Z D).subschemeι ≫ π) :
    Blowup.IsBlowupAlongIdealSheaf q (Z.comap j) := by
  subst hD
  have h2 := strictTransformLiftOfClosedImmersion_comp j π Z
  have h3 : q = strictTransformLiftOfClosedImmersion j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact isBlowupAlongIdealSheaf_strictTransformLiftOfClosedImmersion j π Z hπ
private theorem isBlowupAlongIdealSheaf_coprod_desc_of_disjoint_cover {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (hjW : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (hIW : I.comap W.ι = ⊤)
    (gV : A' ⟶ V.toScheme) (hgv : gV ≫ V.ι = g)
    (hblow : Blowup.IsBlowupAlongIdealSheaf gV (I.comap V.ι)) :
    Blowup.IsBlowupAlongIdealSheaf (coprod.desc g j) I := by
  have hrl : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inl_eq_preimage g j _ _ hdisj hgV hjW
  have hrr : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inr_eq_preimage g j _ _ hdisj hgV hjW
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrl, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrr, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrr⟩
  have key1 : δ.hom ≫ (coprod.desc g j ∣_ V) = gV := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, hgv]
  have key2 : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : Blowup.IsBlowupAlongIdealSheaf (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := hblow.iso_hom_comp δ.symm
    rw [← key1, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have hisoW : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← key2, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : Blowup.IsBlowupAlongIdealSheaf (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [hIW]
    exact Blowup.IsBlowupAlongIdealSheaf.of_isIso _
  have hoi : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show Blowup.IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.iso_hom_comp (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show Blowup.IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.iso_hom_comp (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
end EmbeddedBlowupSequence
namespace EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
variable (S : EmbeddedBlowupSequence k Y pY)
end EmbeddedBlowupSequence
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
variable (S : EmbeddedBlowupSequence k Y pY)
namespace FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
theorem _root_.solution [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact pY] (i : ℕ) (hi : i < S.length)
    (h : IsOpen (S.detachedLocus i))
    (hN : ∀ j ≤ S.length, AlgebraicGeometry.IsNoetherian (S.schemeAt j)) :
    Blowup.IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedι i)) (S.centerOffDetached i) := by
  have hn0 : AlgebraicGeometry.IsNoetherian (S.schemeAt i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.schemeAt (i + 1)) := hN (i + 1) hi
  have hns0 : TopologicalSpace.NoetherianSpace ↥(S.schemeAt i) := inferInstance
  have hns1 : TopologicalSpace.NoetherianSpace ↥(S.schemeAt (i + 1)) := inferInstance
  have hnsA : TopologicalSpace.NoetherianSpace ↥(S.strictTransform i) :=
    S.noetherianSpace_strictTransform_of_noetherianSpace_schemeAt i hns0
  have hnsA1 : TopologicalSpace.NoetherianSpace ↥(S.strictTransform (i + 1)) :=
    S.noetherianSpace_strictTransform_of_noetherianSpace_schemeAt (i + 1) hns1
  have hred : AlgebraicGeometry.IsReduced (S.strictTransform i) :=
    S.isReduced_strictTransform_of_isNoetherian hN i hi.le
  have hqcst : AlgebraicGeometry.QuasiCompact
      (EmbeddedResolution.strictTransformι (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)) :=
    S.quasiCompact_strictTransformι_blowdown i hns1
  have hUc : IsClosed ((S.detachedOpens i h : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) := by
    rw [S.coe_detachedOpens i h]
    exact S.isClosed_detachedLocus i
  have hdetached : S.detachedIdeal i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.detachedOpens i h : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.strictTransform i)) := by
    rw [S.detachedIdeal_eq i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.detachedClosure i : TopologicalSpace.Closeds ↥(S.strictTransform i)) :
        Set ↥(S.strictTransform i)) =
      ((S.detachedOpens i h : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i))
    rw [S.detachedClosure_coe i, S.coe_detachedOpens i h]
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_eq_vanishingIdeal (S.detachedOpens i h) hUc
    (S.detachedIdeal i) hdetached
  have hblowA : Blowup.IsBlowupAlongIdealSheaf (S.strictTransformMap i) (S.comapAmbientCenter i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.schemeAt (i + 1)) := inferInstance
    have hmono : Mono (S.strictTransformι i) := inferInstance
    exact isBlowupAlongIdealSheaf_lift_of_comp_eq (S.strictTransformι i) (S.blowdown i) (S.ambientCenter i)
      (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism i hi) (S.strictTransformIdeal i) (by simp) (S.strictTransformMap i)
      (S.strictTransformMap_comp_strictTransformι i)
  have hstrict : ∀ x : ↥(S.strictTransform (i + 1)),
      (S.strictTransformMap i).base x ∈
        ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) := by
    have hVcl : IsClosed ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) :=
      S.isClosed_detachedClosureCompl i hnsA h
    have himV : IsClosed (⇑(S.strictTransformι i).base ''
        ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictTransformι i)).isClosedMap _ hVcl
    have hsub : (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
          ((S.ambientCenter i).support : Set ↥(S.schemeAt i)))
        ⊆ ⇑(S.strictTransformι i).base ''
            ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.image_detachedLocus_subset_ambientCenter_support i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.detachedClosure i : TopologicalSpace.Closeds ↥(S.strictTransform i)) :
          Set ↥(S.strictTransform i)) := by
        by_contra hz2
        exact hz (by rw [S.detachedClosureCompl_coe i]; exact hz2)
      rw [S.detachedClosure_coe i] at hz'
      exact hz'
    intro x
    have h1 : (S.strictTransformι (i + 1)).base x ∈
        ((S.strictTransformIdeal (i + 1)).support : Set ↥(S.schemeAt (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.strictTransformIdeal_succ i,
      support_strictTransform_eq_closure_preimage (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)] at h1
    have h2 : closure (⇑(S.blowdown i).base ⁻¹'
          (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
            ((S.ambientCenter i).support : Set ↥(S.schemeAt i))))
        ⊆ ⇑(S.blowdown i).base ⁻¹' (⇑(S.strictTransformι i).base ''
            ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (himV.preimage (S.blowdown i).base.hom.continuous)
    obtain ⟨v, hv, hveq⟩ := h2 h1
    have h3 : (S.strictTransformι i).base ((S.strictTransformMap i).base x)
        = (S.blowdown i).base ((S.strictTransformι (i + 1)).base x) := by
      have hc := congrArg (fun f : S.strictTransform (i + 1) ⟶ S.schemeAt i => f.base x)
        (S.strictTransformMap_comp_strictTransformι i)
      simpa using hc
    have h4 : (S.strictTransformι i).base v = (S.strictTransformι i).base ((S.strictTransformMap i).base x) := by
      rw [h3, hveq]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictTransformι i)).injective h4
    rw [← h5]
    exact hv
  have hζr : Set.range ⇑(𝟙 (S.strictTransform (i + 1))).base
      = Set.range ⇑(S.strictTransformMap i ⁻¹ᵁ (S.detachedClosureCompl i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.strictTransform (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact hstrict z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.strictTransform (i + 1) ≅ (S.strictTransformMap i ⁻¹ᵁ (S.detachedClosureCompl i)).toScheme,
      ζ.hom ≫ (S.strictTransformMap i ⁻¹ᵁ (S.detachedClosureCompl i)).ι = 𝟙 (S.strictTransform (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hζr, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hζr⟩
  have hgv : (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.detachedClosureCompl i))) ≫ (S.detachedClosureCompl i).ι
      = S.strictTransformMap i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have hnU : TopologicalSpace.NoetherianSpace ↥((S.detachedClosureCompl i).toScheme) :=
    ((S.detachedClosureCompl i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have hnW : TopologicalSpace.NoetherianSpace
      ↥(((S.comapAmbientCenter i).comap (S.detachedClosureCompl i).ι).subscheme) :=
    noetherianSpace_of_isClosedImmersion
      ((S.comapAmbientCenter i).comap (S.detachedClosureCompl i).ι).subschemeι hnU
  have hq1 : AlgebraicGeometry.QuasiCompact
      (((S.comapAmbientCenter i).comap (S.detachedClosureCompl i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hq2 : AlgebraicGeometry.QuasiCompact
      ((((S.comapAmbientCenter i).comap (S.detachedClosureCompl i).ι).subschemeι) ≫
        (S.detachedClosureCompl i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hWeq : (S.centerOffDetached i).comap (S.detachedClosureCompl i).ι
      = (S.comapAmbientCenter i).comap (S.detachedClosureCompl i).ι := by
    rw [S.centerOffDetached_eq i]
    exact comap_ker_subschemeι_comp _ _
  have hblowV : Blowup.IsBlowupAlongIdealSheaf (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.detachedClosureCompl i)))
      ((S.centerOffDetached i).comap (S.detachedClosureCompl i).ι) := by
    rw [hWeq]
    exact (hblowA.restrict (S.detachedClosureCompl i)).iso_hom_comp ζ
  have hIW : (S.centerOffDetached i).comap (S.detachedOpens i h).ι = ⊤ := by
    refine Blowup.comap_eq_top_of_notMem_support _ _ ?_
    intro x hx
    have h1 : (S.detachedOpens i h).ι.base x ∈
        ((S.detachedClosureCompl i : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) :=
      S.support_centerOffDetached_subset_detachedClosureCompl i hnsA h hx
    have h2 : (S.detachedOpens i h).ι.base x ∈
        ((S.detachedOpens i h : (S.strictTransform i).Opens) : Set ↥(S.strictTransform i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_detachedOpens_detachedClosureCompl i h hnsA) h2 h1
  refine isBlowupAlongIdealSheaf_coprod_desc_of_disjoint_cover (S.strictTransformMap i) (S.detachedι i) (S.centerOffDetached i)
      (S.detachedClosureCompl i) (S.detachedOpens i h) ((S.disjoint_detachedOpens_detachedClosureCompl i h hnsA).symm)
      ?_ hstrict ?_ e he hIW (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.detachedClosureCompl i))) hgv hblowV
  · rw [Set.union_comm]
    exact S.union_detachedOpens_detachedClosureCompl i h hnsA
  · intro y
    have hy : (S.detachedι i).base y ∈ Set.range ⇑(S.detachedOpens i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.detachedIdeal i).subscheme ⟶ S.strictTransform i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy
end FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
